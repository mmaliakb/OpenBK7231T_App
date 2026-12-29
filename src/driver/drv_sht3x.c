#include "../new_common.h"
#include "../new_pins.h"
#include "../new_cfg.h"
// Commands register, execution API and cmd tokenizer
#include "../cmnds/cmd_public.h"
#include "../mqtt/new_mqtt.h"
#include "../logging/logging.h"
#include "drv_local.h"
#include "drv_uart.h"
#include "../httpserver/new_http.h"
#include "../hal/hal_pins.h"
#include "../hal/hal_adc.h"
#include "../httpclient/http_client.h"
#include "../littlefs/our_lfs.h"
#include "../cmnds/cmd_public.h"

#include "drv_sht3x.h"
#if PLATFORM_ARMINO
#include <modules/pm.h>
#include <driver/aon_rtc.h>
#include <driver/gpio.h>
#endif

extern unsigned int g_deltaTimeMS;
extern void HAL_DisableEnhancedFastConnect();


#define SHT3X_I2C_ADDR (0x44 << 1)

static byte channel_temp = 0, channel_humid = 0, g_sht_secondsUntilNextMeasurement = 1, g_sht_secondsBetweenMeasurements = 10;
static float g_temp = 0.0, g_humid = 0.0, g_caltemp = 0.0, g_calhum = 0.0;
static bool g_shtper = false;
static softI2C_t g_softI2C;
static bool g_is_sht4x = false;
static bool g_lcd_ok = false;
static bool g_lcd_unit_f = false;

// Battery monitoring (P2 = MOSFET enable, P24 = 1/2 VBAT divider ADC)
static int g_bat_adc = 0;
static int g_bat_mv = 4500;
static int g_bat_pct = 100;
static int g_bat_timer_s = 0;

// LCD Wi-Fi icon blink states & dual-button 5s Wi-Fi AP reset state machine
static bool g_combo_blinking = false;
static bool g_wifi_blink_phase = false;
static bool g_ap_blink_phase = false;

// MeraSense server push, Piggyback config sync & LittleFS persistence
#define MS_CFG_FILE "ms_cfg.txt"
static char g_ms_server_url[128] = "";
static int g_ms_check_sec = 120;
static int g_ms_report_sec = 900;
static int g_ms_delta_t_x10 = 3;   // 0.3 C
static int g_ms_delta_h_x10 = 20;  // 2.0 %
static int g_ms_sleep_en = 0;      // Enabled in Faz 4 after Wi-Fi + Server URL configured
static int g_ms_stay_awake_s = 0;
static int g_ms_last_sent_t_x10 = -9999;
static int g_ms_last_sent_h_x10 = -9999;
static int g_ms_since_report_s = 0;
static int g_ms_sleep_grace_s = 0;
static bool g_ms_cfg_loaded = false;
static bool g_ms_boot_pushed = false;
static int g_ms_push_timer_s = 0;
static bool g_ms_push_busy = false;
static char g_ms_resp_buf[512];
static int g_ms_resp_len = 0;
static char g_ms_pending_ota[160] = "";

static int ms_parse_int_field(const char* json, const char* key, int* out) {
	char pat[32];
	snprintf(pat, sizeof(pat), "\"%s\":", key);
	const char* p = strstr(json, pat);
	if (!p) return 0;
	p += strlen(pat);
	while (*p == ' ' || *p == '\t') p++;
	if (!((*p >= '0' && *p <= '9') || *p == '-')) return 0;
	*out = atoi(p);
	return 1;
}

static int ms_parse_float_x10(const char* json, const char* key, int* out) {
	char pat[32];
	snprintf(pat, sizeof(pat), "\"%s\":", key);
	const char* p = strstr(json, pat);
	if (!p) return 0;
	p += strlen(pat);
	while (*p == ' ' || *p == '\t') p++;
	if (!((*p >= '0' && *p <= '9') || *p == '-')) return 0;
	int neg = 0;
	if (*p == '-') { neg = 1; p++; }
	int whole = atoi(p);
	while (*p >= '0' && *p <= '9') p++;
	int frac = 0;
	if (*p == '.') {
		p++;
		if (*p >= '0' && *p <= '9') frac = *p - '0';
	}
	int val = whole * 10 + frac;
	*out = neg ? -val : val;
	return 1;
}

static int ms_parse_str_field(const char* json, const char* key, char* out, int maxlen) {
	char pat[32];
	snprintf(pat, sizeof(pat), "\"%s\":\"", key);
	const char* p = strstr(json, pat);
	if (!p) return 0;
	p += strlen(pat);
	int i = 0;
	while (*p && *p != '"' && i < maxlen - 1) {
		out[i++] = *p++;
	}
	out[i] = 0;
	return 1;
}

static void merasense_save_cfg(void) {
#if ENABLE_LITTLEFS
	if (!lfs_present()) {
		init_lfs(1);
	}
	if (!lfs_present()) return;
	lfs_file_t f;
	if (lfs_file_open(&lfs, &f, MS_CFG_FILE, LFS_O_WRONLY | LFS_O_CREAT | LFS_O_TRUNC) >= 0) {
		char buf[256];
		int n = snprintf(buf, sizeof(buf),
			"url=%s\nunitF=%d\ncheckSec=%d\nreportSec=%d\ndeltaTx10=%d\ndeltaHx10=%d\nsleepEn=%d\n",
			g_ms_server_url, g_lcd_unit_f ? 1 : 0, g_ms_check_sec, g_ms_report_sec,
			g_ms_delta_t_x10, g_ms_delta_h_x10, g_ms_sleep_en);
		if (n > 0) lfs_file_write(&lfs, &f, buf, (lfs_size_t)n);
		lfs_file_close(&lfs, &f);
	}
#endif
}

static void merasense_load_cfg(void) {
	if (g_ms_cfg_loaded) return;
	g_ms_cfg_loaded = true;
#if ENABLE_LITTLEFS
	if (!lfs_present()) {
		init_lfs(0);
	}
	if (!lfs_present()) return;
	lfs_file_t f;
	if (lfs_file_open(&lfs, &f, MS_CFG_FILE, LFS_O_RDONLY) >= 0) {
		char buf[256];
		memset(buf, 0, sizeof(buf));
		lfs_ssize_t n = lfs_file_read(&lfs, &f, buf, sizeof(buf) - 1);
		lfs_file_close(&lfs, &f);
		if (n > 0) {
			char* line = strtok(buf, "\r\n");
			while (line) {
				if (strncmp(line, "url=", 4) == 0) {
					strncpy(g_ms_server_url, line + 4, sizeof(g_ms_server_url) - 1);
					g_ms_server_url[sizeof(g_ms_server_url) - 1] = 0;
				}
				else if (strncmp(line, "unitF=", 6) == 0) g_lcd_unit_f = (atoi(line + 6) != 0);
				else if (strncmp(line, "checkSec=", 9) == 0) { int v = atoi(line + 9); if (v >= 15) g_ms_check_sec = v; }
				else if (strncmp(line, "reportSec=", 10) == 0) { int v = atoi(line + 10); if (v >= 30) g_ms_report_sec = v; }
				else if (strncmp(line, "deltaTx10=", 10) == 0) { int v = atoi(line + 10); if (v >= 1) g_ms_delta_t_x10 = v; }
				else if (strncmp(line, "deltaHx10=", 10) == 0) { int v = atoi(line + 10); if (v >= 5) g_ms_delta_h_x10 = v; }
				else if (strncmp(line, "sleepEn=", 8) == 0) g_ms_sleep_en = (atoi(line + 8) != 0) ? 1 : 0;
				line = strtok(NULL, "\r\n");
			}
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense cfg loaded: url=%s unit=%s check=%d report=%d sleep=%d",
				g_ms_server_url, g_lcd_unit_f ? "F" : "C", g_ms_check_sec, g_ms_report_sec, g_ms_sleep_en);
		}
	}
#endif
}

const char* MeraSense_GetServerUrl(void) {
	merasense_load_cfg();
	return g_ms_server_url;
}

int MeraSense_SetServerUrl(const char* url) {
	merasense_load_cfg();
	if (!url) return 0;
	if (strcmp(g_ms_server_url, url) == 0) return 0;
	strncpy(g_ms_server_url, url, sizeof(g_ms_server_url) - 1);
	g_ms_server_url[sizeof(g_ms_server_url) - 1] = 0;
	merasense_save_cfg();
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense server URL saved: %s", g_ms_server_url);
	g_ms_boot_pushed = false;
	return 1;
}

#define BL55073_I2C_ADDR (0x3E << 1)

// Segment bit mapping for Novato WSN-01P / MeraSense (SL55073 / BL55073):
// b0=a(0x01), b1=b(0x02), b2=c(0x04), b3=d(0x08), b4=extra(0x10), b5=f(0x20), b6=g(0x40), b7=e(0x80)
static const uint8_t g_lcd_digits[10] = {
	0xAF, // 0
	0x06, // 1
	0xCB, // 2
	0x4F, // 3
	0x66, // 4
	0x6D, // 5
	0xED, // 6
	0x07, // 7
	0xEF, // 8
	0x6F, // 9
};

static uint8_t sht_crc8(const uint8_t* data, int len) {
	uint8_t crc = 0xFF;
	for (int i = 0; i < len; i++) {
		crc ^= data[i];
		for (int b = 0; b < 8; b++) {
			crc = (crc & 0x80) ? (uint8_t)((crc << 1) ^ 0x31) : (uint8_t)(crc << 1);
		}
	}
	return crc;
}

static bool sht4x_probe_serial(uint8_t sn[6]) {
	bool s0 = Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	bool s1 = Soft_I2C_WriteByte(&g_softI2C, 0x89);
	Soft_I2C_Stop(&g_softI2C);
	if (!s0 || !s1) return false;
	rtos_delay_milliseconds(2);
	bool sr = Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
	Soft_I2C_ReadBytes(&g_softI2C, sn, 6);
	Soft_I2C_Stop(&g_softI2C);
	if (!sr) return false;
	return (sht_crc8(sn, 2) == sn[2]) && (sht_crc8(sn + 3, 2) == sn[5]);
}

static void merasense_read_battery(void) {
	HAL_PIN_Setup_Output(2);
	HAL_PIN_SetOutputValue(2, 1);
	rtos_delay_milliseconds(6);
	int raw = HAL_ADC_Read(24);
	HAL_PIN_SetOutputValue(2, 0);
	if (raw > 100) {
		g_bat_adc = raw;
		g_bat_mv = (raw * 4500) / 3071;
		int pct = ((raw - 2250) * 100) / (2980 - 2250);
		if (pct < 0) pct = 0;
		if (pct > 100) pct = 100;
		g_bat_pct = pct;
		CHANNEL_Set(2, g_bat_pct, 0);
	}
}

static bool bl55073_init(bool send_reset) {
	static const uint8_t init_full[6] = { 0xEA, 0xD8, 0xBC, 0xF0, 0xFC, 0x00 };
	static const uint8_t init_warm[5] = { 0xD8, 0xBC, 0xF0, 0xFC, 0x00 };
	const uint8_t* seq = send_reset ? init_full : init_warm;
	int len = send_reset ? 6 : 5;
	bool ok = Soft_I2C_Start(&g_softI2C, BL55073_I2C_ADDR);
	if (!ok) {
		Soft_I2C_Stop(&g_softI2C);
		return false;
	}
	for (int i = 0; i < len; i++) {
		if (!Soft_I2C_WriteByte(&g_softI2C, seq[i])) {
			ok = false;
			break;
		}
	}
	Soft_I2C_Stop(&g_softI2C);
	return ok;
}

static void bl55073_update(float temp_c, float hum) {
	if (!g_lcd_ok) return;
	uint8_t ram[18];
	for (int i = 0; i < 18; i++) ram[i] = 0x00;

	// Byte 5: unit (0x0A = deg C, 0x0C = deg F)
	ram[5] = g_lcd_unit_f ? 0x0C : 0x0A;

	// Byte 6 upper nibble: battery outline (0x80) + 3 bars (0x10, 0x20, 0x40)
	uint8_t bat_bits = 0x80;
	if (g_bat_pct >= 70) bat_bits = 0xF0;
	else if (g_bat_pct >= 40) bat_bits = 0xB0;
	else if (g_bat_pct >= 15) bat_bits = 0x90;

	// Byte 6 lower nibble: Wi-Fi + link icon (0x0F)
	uint8_t wifi_bits = 0x00;
	if (g_combo_blinking) {
		wifi_bits = g_wifi_blink_phase ? 0x0F : 0x00;
	}
	else if (Main_IsOpenAccessPointMode()) {
		wifi_bits = g_ap_blink_phase ? 0x0F : 0x00;
	}
	else if (Main_HasWiFiConnected()) {
		wifi_bits = 0x0F;
	}
	ram[6] = bat_bits | wifi_bits;

	// Temperature (in C or F)
	float tv = g_lcd_unit_f ? (temp_c * 1.8f + 32.0f) : temp_c;
	int ti = (int)(tv * 10.0f + (tv >= 0.0f ? 0.5f : -0.5f));
	bool neg = (ti < 0);
	int ati = neg ? -ti : ti;
	if (ati > 1999) ati = 1999;

	int hundreds = ati / 1000;
	int tens = (ati / 100) % 10;
	int ones = (ati / 10) % 10;
	int tenths = ati % 10;

	uint8_t b7 = 0;
	if (hundreds >= 1) b7 |= 0x10; // '1' hundreds segment
	if (tens > 0 || hundreds > 0) b7 |= g_lcd_digits[tens];
	else if (neg) b7 |= 0x40; // minus sign in tens slot for -9.9..-0.1

	ram[7] = b7;
	ram[8] = g_lcd_digits[ones] | 0x10;   // thermometer icon
	ram[9] = g_lcd_digits[tenths] | 0x10; // decimal point

	// Humidity (0.0 .. 99.9%)
	int hi = (int)(hum * 10.0f + 0.5f);
	if (hi < 0) hi = 0;
	if (hi > 999) hi = 999;

	int h_tens = (hi / 100) % 10;
	int h_ones = (hi / 10) % 10;
	int h_tenths = hi % 10;

	ram[10] = (hi >= 100 ? g_lcd_digits[h_tens] : 0x00) | 0x10; // droplet icon
	ram[11] = g_lcd_digits[h_ones];
	ram[12] = g_lcd_digits[h_tenths] | 0x10; // decimal point

	// Byte 13: % (0x10), WET (0x20), COMFORT (0x40), DRY (0x80)
	uint8_t b13 = 0x10;
	if (hum < 40.0f) b13 |= 0x80;
	else if (hum <= 60.0f) b13 |= 0x40;
	else b13 |= 0x20;
	ram[13] = b13;

	Soft_I2C_Start(&g_softI2C, BL55073_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x00); // ADSET 0x00
	for (int i = 0; i < 18; i++) {
		Soft_I2C_WriteByte(&g_softI2C, ram[i]);
	}
	Soft_I2C_Stop(&g_softI2C);
}

static void merasense_handle_piggyback(const char* json) {
	int changed = 0;
	int val = 0;
	if (ms_parse_int_field(json, "unitF", &val)) {
		bool nf = (val != 0);
		if (nf != g_lcd_unit_f) {
			g_lcd_unit_f = nf;
			changed = 1;
			bl55073_update(g_temp, g_humid);
		}
	}
	if (ms_parse_int_field(json, "checkSec", &val) && val >= 15 && val != g_ms_check_sec) {
		g_ms_check_sec = val; changed = 1;
	}
	if (ms_parse_int_field(json, "reportSec", &val) && val >= 30 && val != g_ms_report_sec) {
		g_ms_report_sec = val; changed = 1;
	}
	if (ms_parse_float_x10(json, "deltaT", &val) && val >= 1 && val != g_ms_delta_t_x10) {
		g_ms_delta_t_x10 = val; changed = 1;
	}
	if (ms_parse_float_x10(json, "deltaH", &val) && val >= 5 && val != g_ms_delta_h_x10) {
		g_ms_delta_h_x10 = val; changed = 1;
	}
	if (ms_parse_int_field(json, "sleep", &val)) {
		int ns = (val != 0) ? 1 : 0;
		if (ns != g_ms_sleep_en) {
			g_ms_sleep_en = ns; changed = 1;
		}
	}
	if (ms_parse_int_field(json, "stayAwakeSec", &val) && val > 0) {
		g_ms_stay_awake_s = val;
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense piggyback stayAwake=%ds", val);
	}
	char ota[160];
	ota[0] = 0;
	if (ms_parse_str_field(json, "otaUrl", ota, sizeof(ota)) && ota[0] != 0) {
		strncpy(g_ms_pending_ota, ota, sizeof(g_ms_pending_ota) - 1);
		g_ms_pending_ota[sizeof(g_ms_pending_ota) - 1] = 0;
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense piggyback OTA queued: %s", g_ms_pending_ota);
	}
	if (changed) {
		merasense_save_cfg();
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense cfg synced: unit=%s check=%d report=%d sleep=%d",
			g_lcd_unit_f ? "F" : "C", g_ms_check_sec, g_ms_report_sec, g_ms_sleep_en);
	}
}

#if ENABLE_SEND_POSTANDGET
static int merasense_http_cb(httprequest_t* request) {
	if (!request) return 0;
	if (request->state == 0) {
		g_ms_resp_len = 0;
		g_ms_resp_buf[0] = 0;
	}
	else if (request->state == 1) {
		int n = (int)request->client_data.response_buf_filled;
		if (n > 0 && request->client_data.response_buf) {
			int space = (int)sizeof(g_ms_resp_buf) - 1 - g_ms_resp_len;
			if (n > space) n = space;
			if (n > 0) {
				memcpy(g_ms_resp_buf + g_ms_resp_len, request->client_data.response_buf, n);
				g_ms_resp_len += n;
				g_ms_resp_buf[g_ms_resp_len] = 0;
			}
		}
	}
	else if (request->state == 2) {
		g_ms_push_busy = false;
		if (g_ms_resp_len > 0 && strstr(g_ms_resp_buf, "\"ok\":true")) {
			merasense_handle_piggyback(g_ms_resp_buf);
		}
		else {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense push resp (%d): %s", request->client.response_code, g_ms_resp_buf);
		}
	}
	else if (request->state < 0) {
		g_ms_push_busy = false;
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense push err state=%d", request->state);
	}
	return 0;
}

static int ms_extract_port(const char* url) {
	const char* p = strstr(url, "://");
	p = p ? (p + 3) : url;
	const char* slash = strchr(p, '/');
	const char* colon = strchr(p, ':');
	if (colon && (!slash || colon < slash)) {
		int port = atoi(colon + 1);
		if (port > 0 && port < 65536) return port;
	}
	return (strncmp(url, "https://", 8) == 0) ? 443 : 80;
}

static void merasense_push_now(const char* wake_reason) {
	merasense_load_cfg();
	if (g_ms_server_url[0] == 0) return;
	if (!Main_HasWiFiConnected()) return;
	if (g_ms_push_busy) return;

	uint8_t mac[6] = { 0 };
	WiFI_GetMacAddress((char*)mac);

	int post_len = 256;
	char* post = (char*)os_malloc(post_len);
	char* url = (char*)os_malloc(strlen(g_ms_server_url) + 1);
	char* resp = (char*)os_malloc(384);
	httprequest_t* req = (httprequest_t*)os_malloc(sizeof(httprequest_t));
	if (!post || !url || !resp || !req) {
		if (post) os_free(post);
		if (url) os_free(url);
		if (resp) os_free(resp);
		if (req) os_free(req);
		return;
	}
	memset(req, 0, sizeof(httprequest_t));
	memset(resp, 0, 384);
	strcpy(url, g_ms_server_url);

	snprintf(post, post_len,
		"{\"mac\":\"%02X:%02X:%02X:%02X:%02X:%02X\",\"temp\":%.1f,\"hum\":%.1f,\"bat\":%d,\"batMv\":%d,\"unit\":\"%s\",\"fw\":\"MeraSense-2.0\",\"wake\":\"%s\"}",
		mac[0], mac[1], mac[2], mac[3], mac[4], mac[5],
		g_temp, g_humid, g_bat_pct, g_bat_mv,
		g_lcd_unit_f ? "F" : "C",
		wake_reason ? wake_reason : "timer");

	req->url = url;
	req->port = ms_extract_port(url);
	req->method = HTTPCLIENT_POST;
	req->timeout = 5000;
	req->data_callback = merasense_http_cb;
	req->flags = HTTPREQUEST_FLAG_FREE_SELFONDONE | HTTPREQUEST_FLAG_FREE_URLONDONE |
		HTTPREQUEST_FLAG_FREE_POST_BUF | HTTPREQUEST_FLAG_FREE_RESPONSEBUF;
	req->client_data.post_buf = post;
	req->client_data.post_buf_len = (uint32_t)strlen(post);
	req->client_data.post_content_type = "application/json";
	req->client_data.response_buf = resp;
	req->client_data.response_buf_len = 384;

	g_ms_push_busy = true;
	g_ms_push_timer_s = 0;
	g_ms_since_report_s = 0;
	g_ms_last_sent_t_x10 = (int)(g_temp * 10.0f);
	g_ms_last_sent_h_x10 = (int)(g_humid * 10.0f);
	int rc = HTTPClient_Async_SendGeneric(req);
	if (rc != 0) {
		g_ms_push_busy = false;
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense HTTP start failed rc=%d", rc);
	}
}
#else
static void merasense_push_now(const char* wake_reason) { (void)wake_reason; }
#endif

commandResult_t MS_UrlCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	merasense_load_cfg();
	Tokenizer_TokenizeString(args, 0);
	if (Tokenizer_GetArgsCount() >= 1) {
		const char* u = Tokenizer_GetArg(0);
		if (strcmp(u, "clear") == 0) u = "";
		MeraSense_SetServerUrl(u);
		if (u[0] != 0) merasense_push_now("cfg");
	}
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MS_Url: %s", g_ms_server_url);
	return CMD_RES_OK;
}

commandResult_t MS_PushCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	merasense_read_battery();
	SHT3X_Measurecmd();
	merasense_push_now("manual");
	return CMD_RES_OK;
}

commandResult_t MS_ConfigCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	merasense_load_cfg();
	Tokenizer_TokenizeString(args, 0);
	if (Tokenizer_GetArgsCount() >= 5) {
		int cs = Tokenizer_GetArgInteger(0);
		int rs = Tokenizer_GetArgInteger(1);
		float dt = Tokenizer_GetArgFloat(2);
		float dh = Tokenizer_GetArgFloat(3);
		int sl = Tokenizer_GetArgInteger(4);
		if (cs >= 15) g_ms_check_sec = cs;
		if (rs >= 30) g_ms_report_sec = rs;
		if (dt >= 0.1f) g_ms_delta_t_x10 = (int)(dt * 10.0f + 0.5f);
		if (dh >= 0.5f) g_ms_delta_h_x10 = (int)(dh * 10.0f + 0.5f);
		g_ms_sleep_en = (sl != 0) ? 1 : 0;
		merasense_save_cfg();
	}
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MS_Status url=%s unit=%s check=%d report=%d dT=%d.%d dH=%d.%d sleep=%d",
		g_ms_server_url, g_lcd_unit_f ? "F" : "C", g_ms_check_sec, g_ms_report_sec,
		g_ms_delta_t_x10 / 10, g_ms_delta_t_x10 % 10,
		g_ms_delta_h_x10 / 10, g_ms_delta_h_x10 % 10, g_ms_sleep_en);
	return CMD_RES_OK;
}

static void merasense_enter_smart_sleep(void) {
#if PLATFORM_ARMINO
	if (g_ms_check_sec < 15) return;
	alarm_info_t ms_alarm = {
		"ms_ps",
		(rtc_tick_t)((uint32_t)(g_ms_check_sec * 1000) * AON_RTC_MS_TICK_CNT),
		1,
		NULL,
		NULL
	};
	bk_alarm_unregister(AON_RTC_ID_1, ms_alarm.name);
	bk_alarm_register(AON_RTC_ID_1, &ms_alarm);
	bk_gpio_register_wakeup_source(32, GPIO_INT_TYPE_RISING_EDGE);
	bk_gpio_register_wakeup_source(34, GPIO_INT_TYPE_RISING_EDGE);
	bk_pm_wakeup_source_set(PM_WAKEUP_SOURCE_INT_RTC, NULL);
	bk_pm_wakeup_source_set(PM_WAKEUP_SOURCE_INT_GPIO, NULL);
	bk_pm_sleep_mode_set(PM_MODE_LOW_VOLTAGE);
	// After waking from LOW_VOLTAGE sleep (RAM preserved, zero flash wear):
	g_ms_since_report_s += g_ms_check_sec;
	bl55073_init(false); // warm flicker-free LCD refresh
	merasense_read_battery();
	SHT3X_Measurecmd();

	int cur_t = (int)(g_temp * 10.0f);
	int cur_h = (int)(g_humid * 10.0f);
	int dt = cur_t - g_ms_last_sent_t_x10; if (dt < 0) dt = -dt;
	int dh = cur_h - g_ms_last_sent_h_x10; if (dh < 0) dh = -dh;

	if (HAL_PIN_ReadDigitalInput(34)) {
		g_ms_stay_awake_s = 30;
		merasense_push_now("sw2");
	}
	else if (HAL_PIN_ReadDigitalInput(32)) {
		g_lcd_unit_f = !g_lcd_unit_f;
		merasense_save_cfg();
		bl55073_update(g_temp, g_humid);
		merasense_push_now("sw1");
	}
	else if (g_ms_since_report_s >= g_ms_report_sec || dt >= g_ms_delta_t_x10 || dh >= g_ms_delta_h_x10) {
		merasense_push_now(g_ms_since_report_s >= g_ms_report_sec ? "heartbeat" : "delta");
	}
#endif
}

static void merasense_wifi_reset_to_ap(void) {
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "MeraSense: 5s dual-button Wi-Fi reset -> AP setup mode!");
	if (g_lcd_ok) {
		g_combo_blinking = false;
		bl55073_update(g_temp, g_humid);
		Soft_I2C_Start(&g_softI2C, BL55073_I2C_ADDR);
		Soft_I2C_WriteByte(&g_softI2C, 0xF2); // BL55073 hardware blink confirmation
		Soft_I2C_Stop(&g_softI2C);
	}
	CFG_SetWiFiSSID("");
	CFG_SetWiFiPass("");
	CFG_SetWiFiSSID2("");
	CFG_SetWiFiPass2("");
	HAL_DisableEnhancedFastConnect();
	CFG_Save_IfThereArePendingChanges();
	RESET_ScheduleModuleReset(1);
}

commandResult_t SHT3X_WiFiResetAPCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	merasense_wifi_reset_to_ap();
	return CMD_RES_OK;
}

commandResult_t SHT3X_MeasureBatCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	merasense_read_battery();
	bl55073_update(g_temp, g_humid);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "Battery: %d%% (%d mV, adc=%d)", g_bat_pct, g_bat_mv, g_bat_adc);
	return CMD_RES_OK;
}

commandResult_t SHT3X_LCDUnitCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	Tokenizer_TokenizeString(args, 0);
	if (Tokenizer_GetArgsCount() >= 1) {
		g_lcd_unit_f = (Tokenizer_GetArgInteger(0) != 0);
	}
	bl55073_update(g_temp, g_humid);
	merasense_save_cfg();
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "LCD unit: %s", g_lcd_unit_f ? "F" : "C");
	return CMD_RES_OK;
}

commandResult_t SHT3X_LCDToggleUnitCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	g_lcd_unit_f = !g_lcd_unit_f;
	bl55073_update(g_temp, g_humid);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "LCD unit toggled to: %s", g_lcd_unit_f ? "F" : "C");
	return CMD_RES_OK;
}

commandResult_t SHT3X_I2CWCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	Tokenizer_TokenizeString(args, 0);
	int cnt = Tokenizer_GetArgsCount();
	if (cnt < 2) return CMD_RES_NOT_ENOUGH_ARGUMENTS;
	uint8_t addr = (uint8_t)Tokenizer_GetArgInteger(0);
	char acks[64];
	int ai = 0;
	bool ok = Soft_I2C_Start(&g_softI2C, (uint8_t)(addr << 1));
	acks[ai++] = ok ? '1' : '0';
	for (int i = 1; i < cnt && ai < 62; i++) {
		uint8_t b = (uint8_t)Tokenizer_GetArgInteger(i);
		bool a = Soft_I2C_WriteByte(&g_softI2C, b);
		acks[ai++] = a ? '1' : '0';
	}
	acks[ai] = 0;
	Soft_I2C_Stop(&g_softI2C);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "I2CW 0x%02X (%d bytes) ack=%s", addr, cnt - 1, acks);
	return CMD_RES_OK;
}


commandResult_t SHT3X_Calibrate(const void* context, const char* cmd, const char* args, int cmdFlags) {

	Tokenizer_TokenizeString(args, TOKENIZER_ALLOW_QUOTES | TOKENIZER_DONT_EXPAND);
	// following check must be done after 'Tokenizer_TokenizeString',
	// so we know arguments count in Tokenizer. 'cmd' argument is
	// only for warning display
	if (Tokenizer_CheckArgsCountAndPrintWarning(cmd, 2))
	{
		return CMD_RES_NOT_ENOUGH_ARGUMENTS;
	}
	g_caltemp = Tokenizer_GetArgFloat(0);
	g_calhum = Tokenizer_GetArgFloat(1);

	ADDLOG_INFO(LOG_FEATURE_SENSOR, "Calibrate SHT: Calibration done temp %f and humidity %f", g_caltemp, g_calhum);

	return CMD_RES_OK;
}

void SHT3X_StopPer() {
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	// Stop Periodic Data
	Soft_I2C_WriteByte(&g_softI2C, 0x30);
	// medium repeteability
	Soft_I2C_WriteByte(&g_softI2C, 0x93);
	Soft_I2C_Stop(&g_softI2C);
	g_shtper = false;
}

void SHT3X_StartPer(uint8_t msb, uint8_t lsb) {
	// Start Periodic Data capture
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	// Measure per seconds
	Soft_I2C_WriteByte(&g_softI2C, msb);
	// repeteability
	Soft_I2C_WriteByte(&g_softI2C, lsb);
	Soft_I2C_Stop(&g_softI2C);
	g_shtper = true;
}

commandResult_t SHT3X_ChangePer(const void* context, const char* cmd, const char* args, int cmdFlags) {
	uint8_t g_msb, g_lsb;
	Tokenizer_TokenizeString(args, TOKENIZER_ALLOW_QUOTES | TOKENIZER_DONT_EXPAND);
	if (Tokenizer_GetArgsCount() < 2) {
		ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Change Per: no arg using default0x23 0x22");
		g_msb = 0x23;
		g_lsb = 0x22;
	}
	else {
		g_msb = Tokenizer_GetArgInteger(0);
		g_lsb = Tokenizer_GetArgInteger(1);
	}
	SHT3X_StopPer();
	//give some time for SHT to stop Periodicity
	rtos_delay_milliseconds(25);
	SHT3X_StartPer(g_msb, g_lsb);

	ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Change Per : change done");

	return CMD_RES_OK;

}

commandResult_t SHT3X_Heater(const void* context, const char* cmd, const char* args, int cmdFlags) {
	int g_state_heat;
	Tokenizer_TokenizeString(args, TOKENIZER_ALLOW_QUOTES | TOKENIZER_DONT_EXPAND);
	if (Tokenizer_CheckArgsCountAndPrintWarning(cmd, 1)) {
		//ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Heater: 1 or 0 to activate");
		return CMD_RES_NOT_ENOUGH_ARGUMENTS;
	}

	g_state_heat = Tokenizer_GetArgInteger(0);
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);

	if (g_state_heat > 0) {
		// medium repeteability
		Soft_I2C_WriteByte(&g_softI2C, 0x30);
		Soft_I2C_WriteByte(&g_softI2C, 0x6D);
		ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Heater activated");
	}
	else {
		// medium repeteability
		Soft_I2C_WriteByte(&g_softI2C, 0x30);
		Soft_I2C_WriteByte(&g_softI2C, 0x66);
		ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Heater deactivated");
	}
	Soft_I2C_Stop(&g_softI2C);
	return CMD_RES_OK;
}

void SHT3X_MeasurePercmd() {
#if WINDOWS
	// TODO: values for simulator so I can test SHT30 
	// on my Windows machine
	g_temp = 23.4f;
	g_humid = 56.7f;
#else

	uint8_t buff[6];
	unsigned int th, tl, hh, hl;

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	// Ask for fetching data
	Soft_I2C_WriteByte(&g_softI2C, 0xE0);
	// medium repeteability
	Soft_I2C_WriteByte(&g_softI2C, 0x00);
	Soft_I2C_Stop(&g_softI2C);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
	Soft_I2C_ReadBytes(&g_softI2C, buff, 6);
	Soft_I2C_Stop(&g_softI2C);

	th = buff[0];
	tl = buff[1];
	hh = buff[3];
	hl = buff[4];

	g_temp = 175 * ((th * 256 + tl) / 65535.0) - 45.0;
	g_humid = 100 * ((hh * 256 + hl) / 65535.0);
#endif

	g_temp = (int)((g_temp + g_caltemp) * 10.0) / 10.0f;
	g_humid = (int)(g_humid + g_calhum);

	channel_temp = g_cfg.pins.channels[g_softI2C.pin_data];
	channel_humid = g_cfg.pins.channels2[g_softI2C.pin_data];
	CHANNEL_Set(channel_temp, (int)(g_temp * 10), 0);
	CHANNEL_Set(channel_humid, (int)(g_humid), 0);

	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT3X_Measure: Period Temperature:%.2fC Humidity:%.0f%%", g_temp, g_humid);
}

commandResult_t SHT3X_MeasurePer(const void* context, const char* cmd, const char* args, int cmdFlags) {
	SHT3X_MeasurePercmd();
	return CMD_RES_OK;
}
void SHT3X_Measurecmd() {
#if WINDOWS
	g_temp = 23.4f;
	g_humid = 56.7f;
#else
	uint8_t buff[6] = { 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF };
	unsigned int th, tl, hh, hl;

	if (!g_is_sht4x) {
		uint8_t sn_retry[6] = { 0 };
		g_is_sht4x = sht4x_probe_serial(sn_retry);
		if (g_is_sht4x) {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "Re-detected Sensirion SHT4x! SN=%02X%02X%02X%02X", sn_retry[0], sn_retry[1], sn_retry[3], sn_retry[4]);
		}
	}
	if (!g_lcd_ok) {
		g_lcd_ok = bl55073_init(true);
	}
	if (g_is_sht4x) {
		bool a0 = Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
		bool a1 = Soft_I2C_WriteByte(&g_softI2C, 0xFD); // SHT4x high-precision single shot
		Soft_I2C_Stop(&g_softI2C);
		rtos_delay_milliseconds(15);
		bool ar = Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
		Soft_I2C_ReadBytes(&g_softI2C, buff, 6);
		Soft_I2C_Stop(&g_softI2C);

		if (!a0 || !a1 || !ar || sht_crc8(buff, 2) != buff[2] || sht_crc8(buff + 3, 2) != buff[5]) {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT4X read err ack=%d%d/%d raw=%02X%02X%02X%02X%02X%02X",
				a0, a1, ar, buff[0], buff[1], buff[2], buff[3], buff[4], buff[5]);
			return;
		}

		th = buff[0];
		tl = buff[1];
		hh = buff[3];
		hl = buff[4];

		g_temp = 175.0f * ((th * 256 + tl) / 65535.0f) - 45.0f;
		g_humid = 125.0f * ((hh * 256 + hl) / 65535.0f) - 6.0f;
		if (g_humid < 0.0f) g_humid = 0.0f;
		if (g_humid > 100.0f) g_humid = 100.0f;
	}
	else {
		Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
		Soft_I2C_WriteByte(&g_softI2C, 0x24);
		Soft_I2C_WriteByte(&g_softI2C, 0x16);
		Soft_I2C_Stop(&g_softI2C);
		rtos_delay_milliseconds(20);
		Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
		Soft_I2C_ReadBytes(&g_softI2C, buff, 6);
		Soft_I2C_Stop(&g_softI2C);

		th = buff[0];
		tl = buff[1];
		hh = buff[3];
		hl = buff[4];

		g_temp = 175 * ((th * 256 + tl) / 65535.0) - 45.0;
		g_humid = 100 * ((hh * 256 + hl) / 65535.0);
	}
#endif

	g_temp = (int)((g_temp + g_caltemp) * 10.0) / 10.0f;
	g_humid = (int)((g_humid + g_calhum) * 10.0) / 10.0f;

	channel_temp = g_cfg.pins.channels[g_softI2C.pin_data];
	channel_humid = g_cfg.pins.channels2[g_softI2C.pin_data];
	CHANNEL_Set(channel_temp, (int)(g_temp * 10), 0);
	CHANNEL_Set(channel_humid, (int)(g_humid), 0);

	bl55073_update(g_temp, g_humid);

	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "%s_Measure: Temperature:%.1fC Humidity:%.1f%% Bat:%d%%", g_is_sht4x ? "SHT4X" : "SHT3X", g_temp, g_humid, g_bat_pct);
}

commandResult_t SHT3X_Measure(const void* context, const char* cmd, const char* args, int cmdFlags)
{
	SHT3X_Measurecmd();
	return CMD_RES_OK;
}
// StopDriver SHT3X
void SHT3X_StopDriver() {
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "%s: Stopping Driver and reset sensor", g_is_sht4x ? "SHT4X" : "SHT3X");
	if (g_is_sht4x) {
		Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
		Soft_I2C_WriteByte(&g_softI2C, 0x94);
		Soft_I2C_Stop(&g_softI2C);
	}
	else {
		SHT3X_StopPer();
		Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
		Soft_I2C_WriteByte(&g_softI2C, 0x30);
		Soft_I2C_WriteByte(&g_softI2C, 0xA2);
		Soft_I2C_Stop(&g_softI2C);
	}
}

commandResult_t SHT3X_StopPerCmd(const void* context, const char* cmd, const char* args, int cmdFlags) {
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT3X: Stopping periodical capture");
	SHT3X_StopPer();
	return CMD_RES_OK;
}

void SHT3X_GetStatus()
{
	if (g_is_sht4x) {
		uint8_t sn[6] = { 0 };
		if (sht4x_probe_serial(sn)) {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT4X : Serial: %02X%02X%02X%02X", sn[0], sn[1], sn[3], sn[4]);
		}
		else {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT4X : Serial read failed");
		}
		return;
	}
	uint8_t status[2];
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0xf3);
	Soft_I2C_WriteByte(&g_softI2C, 0x2d);
	Soft_I2C_Stop(&g_softI2C);
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
	Soft_I2C_ReadBytes(&g_softI2C, status, 2);
	Soft_I2C_Stop(&g_softI2C);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT : Status: %02X %02X", status[0], status[1]);
}
commandResult_t SHT3X_GetStatusCmd(const void* context, const char* cmd, const char* args, int cmdFlags)
{
	SHT3X_GetStatus();
	return CMD_RES_OK;
}
void SHT3X_ClearStatus()
{
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x30);			//Clear status
	Soft_I2C_WriteByte(&g_softI2C, 0x41);          //clear status
	Soft_I2C_Stop(&g_softI2C);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT: Clear status");
}
commandResult_t SHT3X_ClearStatusCmd(const void* context, const char* cmd, const char* args, int cmdFlags)
{
	SHT3X_ClearStatus();
	return CMD_RES_OK;
}
// Alert management for SHT3X
static void SHT3X_ReadAlertLimitData(float* humidity, float* temperature)
{
	uint8_t data[2];
	uint16_t finaldata;
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR | 1);
	Soft_I2C_ReadBytes(&g_softI2C, data, 2);
	Soft_I2C_Stop(&g_softI2C);
	ADDLOG_DEBUG(LOG_FEATURE_SENSOR, "SHT Get alert: Reading below value %02X %02X", data[0], data[1]);
	finaldata = (data[0] << 8) | data[1];
	(*humidity) = 100.0f * (finaldata & 0xFE00) / 65535.0f;
	finaldata = finaldata << 7;
	ADDLOG_DEBUG(LOG_FEATURE_SENSOR, "SHT Get alert: Reading below final value %04X", finaldata);
	(*temperature) = (175.0f * finaldata / 65535.0f) - 45.0f;
}

static uint8_t SHT3X_CalcCrc(uint8_t* data)
{
	uint8_t bit;        // bit mask
	uint8_t crc = 0xFF; // calculated checksum

	// calculates 8-Bit checksum with given polynomial
	crc ^= (data[0]);
	for (bit = 8; bit > 0; --bit)
	{
		if ((crc & 0x80))
		{
			crc = (crc << 1) ^ 0x131;
		}
		else
		{
			crc = (crc << 1);
		}
	}

	crc ^= (data[1]);
	for (bit = 8; bit > 0; --bit)
	{
		if ((crc & 0x80))
		{
			crc = (crc << 1) ^ 0x131;
		}
		else
		{
			crc = (crc << 1);
		}
	}

	return crc;
}

void SHT3X_WriteAlertLimitData(float humidity, float temperature)
{
	uint8_t data[2], checksum;
	uint16_t finaldata;
	uint16_t rawHumidity, rawTemperature;
	if ((humidity < 0.0f) || (humidity > 100.0f)
		|| (temperature < -45.0f) || (temperature > 130.0f))
	{
		ADDLOG_INFO(LOG_FEATURE_CMD, "SHT Set Alert: Value out of limit");
	}
	else
	{
		rawHumidity = humidity / 100.0f * 65535.0f;
		rawTemperature = (temperature + 45.0f) / 175.0f * 65535.0f;
		ADDLOG_DEBUG(LOG_FEATURE_SENSOR, "SHT Set alert: Raw Value temp/hum %02X %02X", rawTemperature, rawHumidity);
		finaldata = (rawHumidity & 0xFE00) | ((rawTemperature >> 7) & 0x001FF);
		data[0] = finaldata >> 8;
		data[1] = finaldata & 0xFF;
		checksum = SHT3X_CalcCrc(data);
		Soft_I2C_WriteByte(&g_softI2C, data[0]);
		Soft_I2C_WriteByte(&g_softI2C, data[1]);
		Soft_I2C_WriteByte(&g_softI2C, checksum);
		ADDLOG_DEBUG(LOG_FEATURE_SENSOR, "SHT Set alert: writing below value %02X %02X %02X", data[0], data[1], checksum);
	}
}

void SHT3X_GetAlertLimits()
{
	float temperatureLowSet, temperatureLowClear, temperatureHighClear, temperatureHighSet;
	float humidityLowSet, humidityLowClear, humidityHighClear, humidityHighSet;
	// read humidity & temperature alter limits, high set
	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0xe1);
	Soft_I2C_WriteByte(&g_softI2C, 0x1f);
	Soft_I2C_Stop(&g_softI2C);
	SHT3X_ReadAlertLimitData(&humidityHighSet, &temperatureHighSet);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0xe1);
	Soft_I2C_WriteByte(&g_softI2C, 0x14);
	Soft_I2C_Stop(&g_softI2C);
	SHT3X_ReadAlertLimitData(&humidityHighClear, &temperatureHighClear);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0xe1);
	Soft_I2C_WriteByte(&g_softI2C, 0x09);
	Soft_I2C_Stop(&g_softI2C);
	SHT3X_ReadAlertLimitData(&humidityLowClear, &temperatureLowClear);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0xe1);
	Soft_I2C_WriteByte(&g_softI2C, 0x02);
	Soft_I2C_Stop(&g_softI2C);
	SHT3X_ReadAlertLimitData(&humidityLowSet, &temperatureLowSet);

	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT: Read Alert conf _ Temp: %f / %f / %f / %f", temperatureLowSet, temperatureLowClear, temperatureHighClear, temperatureHighSet);
	addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SHT: Read Alert conf _ Hum: %f / %f / %f / %f", humidityLowSet, humidityLowClear, humidityHighClear, humidityHighSet);
}
commandResult_t SHT3X_ReadAlertCmd(const void* context, const char* cmd, const char* args, int cmdFlags)
{
	SHT3X_GetAlertLimits();
	return CMD_RES_OK;
}

commandResult_t SHT3X_SetAlertCmd(const void* context, const char* cmd, const char* args, int cmdFlags)
{
	float temperatureLowSet, temperatureLowClear, temperatureHighClear, temperatureHighSet;
	float humidityLowSet, humidityLowClear, humidityHighClear, humidityHighSet;
	Tokenizer_TokenizeString(args, TOKENIZER_ALLOW_QUOTES);
	if (Tokenizer_CheckArgsCountAndPrintWarning(cmd, 4)) {
		return CMD_RES_NOT_ENOUGH_ARGUMENTS;
	}
	//ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT Set alert: require Temp low/high and Humidity low/high arg");
	temperatureHighSet = Tokenizer_GetArgFloat(0);
	temperatureLowSet = Tokenizer_GetArgFloat(1);
	temperatureLowClear = Tokenizer_GetArgFloat(1) + 0.5;
	temperatureHighClear = Tokenizer_GetArgFloat(0) - 0.5;

	humidityHighSet = Tokenizer_GetArgFloat(2);
	humidityLowSet = Tokenizer_GetArgFloat(3);
	humidityLowClear = Tokenizer_GetArgFloat(3) + 2.0f;
	humidityHighClear = Tokenizer_GetArgFloat(2) - 2.0f;

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x61);
	Soft_I2C_WriteByte(&g_softI2C, 0x1d);
	SHT3X_WriteAlertLimitData(humidityHighSet, temperatureHighSet);
	Soft_I2C_Stop(&g_softI2C);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x61);
	Soft_I2C_WriteByte(&g_softI2C, 0x16);
	SHT3X_WriteAlertLimitData(humidityHighClear, temperatureHighClear);
	Soft_I2C_Stop(&g_softI2C);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x61);
	Soft_I2C_WriteByte(&g_softI2C, 0x0B);
	SHT3X_WriteAlertLimitData(humidityLowClear, temperatureLowClear);
	Soft_I2C_Stop(&g_softI2C);

	Soft_I2C_Start(&g_softI2C, SHT3X_I2C_ADDR);
	Soft_I2C_WriteByte(&g_softI2C, 0x61);
	Soft_I2C_WriteByte(&g_softI2C, 0x00);
	SHT3X_WriteAlertLimitData(humidityLowSet, temperatureLowSet);
	Soft_I2C_Stop(&g_softI2C);

	ADDLOG_INFO(LOG_FEATURE_SENSOR, "SHT: set alert for temp %f / %f and humidity %f / %f", temperatureLowSet, temperatureHighSet, humidityLowSet, humidityHighSet);

	return CMD_RES_OK;
}
commandResult_t SHT_cycle(const void* context, const char* cmd, const char* args, int cmdFlags) {

	Tokenizer_TokenizeString(args, TOKENIZER_ALLOW_QUOTES | TOKENIZER_DONT_EXPAND);
	if (Tokenizer_CheckArgsCountAndPrintWarning(cmd, 1)) {
		return CMD_RES_NOT_ENOUGH_ARGUMENTS;
	}
	g_sht_secondsBetweenMeasurements = Tokenizer_GetArgInteger(0);

	ADDLOG_INFO(LOG_FEATURE_CMD, "Measurement will run every %i seconds", g_sht_secondsBetweenMeasurements);

	return CMD_RES_OK;
}
// startDriver SHT3X
void SHT3X_Init() {



	g_softI2C.pin_clk = 9;
	g_softI2C.pin_data = 14;

	g_softI2C.pin_clk = PIN_FindPinIndexForRole(IOR_SHT3X_CLK, g_softI2C.pin_clk);
	g_softI2C.pin_data = PIN_FindPinIndexForRole(IOR_SHT3X_DAT, g_softI2C.pin_data);

	Soft_I2C_PreInit(&g_softI2C);

	{
		uint8_t sn[6] = { 0 };
		for (int attempt = 0; attempt < 4 && !g_is_sht4x; attempt++) {
			g_is_sht4x = sht4x_probe_serial(sn);
			if (!g_is_sht4x) rtos_delay_milliseconds(15);
		}
		if (g_is_sht4x) {
			addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "Detected Sensirion SHT4x! SN=%02X%02X%02X%02X", sn[0], sn[1], sn[3], sn[4]);
		}
		merasense_load_cfg();
		for (int attempt = 0; attempt < 3 && !g_lcd_ok; attempt++) {
			g_lcd_ok = bl55073_init(true);
			if (!g_lcd_ok) rtos_delay_milliseconds(10);
		}
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "BL55073 LCD init: %s", g_lcd_ok ? "OK" : "not found");
		HAL_PIN_Setup_Input_Pulldown(32); // SW1 right button (active-HIGH 3.3V)
		HAL_PIN_Setup_Input_Pulldown(34); // SW2 left button (active-HIGH 3.3V)
		merasense_read_battery();
		addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "Battery init: %d%% (%d mV, adc=%d)", g_bat_pct, g_bat_mv, g_bat_adc);
	}

	SHT3X_GetStatus();


	//cmddetail:{"name":"SHT_cycle","args":"[int]",
	//cmddetail:"descr":"This is the interval between measurements in seconds, by default 10. Max is 255.",
	//cmddetail:"fn":"SHT_cycle","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_Cycle 60"}
	CMD_RegisterCommand("SHT_cycle", SHT_cycle, NULL);
	//cmddetail:{"name":"SHT_Calibrate","args":"[DeltaTemp][DeltaHumidity]",
	//cmddetail:"descr":"Calibrate the SHT Sensor as Tolerance is +/-2 degrees C.",
	//cmddetail:"fn":"SHT3X_Calibrate","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_Calibrate -4 10"}
	CMD_RegisterCommand("SHT_Calibrate", SHT3X_Calibrate, NULL);
	//cmddetail:{"name":"SHT_MeasurePer","args":"",
	//cmddetail:"descr":"Retrieve Periodical measurement for SHT",
	//cmddetail:"fn":"SHT3X_MeasurePer","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_MeasurePer"}
	CMD_RegisterCommand("SHT_MeasurePer", SHT3X_MeasurePer, NULL);
	//cmddetail:{"name":"SHT_LaunchPer","args":"[msb][lsb]",
	//cmddetail:"descr":"Launch/Change periodical capture for SHT Sensor. SHT_SetAlert needs this: the sensor only compares readings against its alert limits while measuring periodically.",
	//cmddetail:"fn":"SHT3X_ChangePer","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_LaunchPer 0x23 0x22"}
	CMD_RegisterCommand("SHT_LaunchPer", SHT3X_ChangePer, NULL);
	//cmddetail:{"name":"SHT_StopPer","args":"",
	//cmddetail:"descr":"Stop periodical capture for SHT Sensor",
	//cmddetail:"fn":"SHT3X_StopPerCmd","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":""}
	CMD_RegisterCommand("SHT_StopPer", SHT3X_StopPerCmd, NULL);
	//cmddetail:{"name":"SHT_Measure","args":"",
	//cmddetail:"descr":"Retrieve OneShot measurement for SHT",
	//cmddetail:"fn":"SHT3X_Measure","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_Measure"}
	CMD_RegisterCommand("SHT_Measure", SHT3X_Measure, NULL);
	//cmddetail:{"name":"SHT_Heater","args":"[1or0]",
	//cmddetail:"descr":"Activate or Deactivate Heater (0 / 1)",
	//cmddetail:"fn":"SHT3X_Heater","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_Heater 1"}
	CMD_RegisterCommand("SHT_Heater", SHT3X_Heater, NULL);
	//cmddetail:{"name":"SHT_GetStatus","args":"",
	//cmddetail:"descr":"Get Sensor Status",
	//cmddetail:"fn":"SHT3X_GetStatusCmd","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_GetStatus"}
	CMD_RegisterCommand("SHT_GetStatus", SHT3X_GetStatusCmd, NULL);
	//cmddetail:{"name":"SHT_ClearStatus","args":"",
	//cmddetail:"descr":"Clear Sensor Status. The sensor powers on with an alert pending, so run this after SHT_SetAlert or ALERT stays high.",
	//cmddetail:"fn":"SHT3X_ClearStatusCmd","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_ClearStatus"}
	CMD_RegisterCommand("SHT_ClearStatus", SHT3X_ClearStatusCmd, NULL);
	//cmddetail:{"name":"SHT_ReadAlert","args":"",
	//cmddetail:"descr":"Get Sensor alert configuration",
	//cmddetail:"fn":"SHT3X_ReadAlertCmd","file":"driver/drv_sht3x.c","requires":"",
	//cmddetail:"examples":"SHT_ReadAlert"}
	CMD_RegisterCommand("SHT_ReadAlert", SHT3X_ReadAlertCmd, NULL);
	//cmddetail:{"name":"SHT_SetAlert","args":"[temp_high, temp_low, hum_high, hum_low]",
	//cmddetail:"descr":"Set Sensor alert configuration. Clear limits are set 0.5 C and 2% inside the given ones. Arguments accept expressions and channel variables. Needs SHT_LaunchPer running, then SHT_ClearStatus.",
	//cmddetail:"fn":"SHT3X_SetAlertCmd","file":"driver/drv_sht3x.c","requires":"all",
	//cmddetail:"examples":"SHT_SetAlert 30 10 80 20"}
	CMD_RegisterCommand("SHT_SetAlert", SHT3X_SetAlertCmd, NULL);
	CMD_RegisterCommand("SHT_I2CW", SHT3X_I2CWCmd, NULL);
	CMD_RegisterCommand("LCD_Unit", SHT3X_LCDUnitCmd, NULL);
	CMD_RegisterCommand("LCD_ToggleUnit", SHT3X_LCDToggleUnitCmd, NULL);
	CMD_RegisterCommand("SHT_MeasureBat", SHT3X_MeasureBatCmd, NULL);
	CMD_RegisterCommand("WiFi_ResetAP", SHT3X_WiFiResetAPCmd, NULL);
	CMD_RegisterCommand("MS_Url", MS_UrlCmd, NULL);
	CMD_RegisterCommand("MS_Push", MS_PushCmd, NULL);
	CMD_RegisterCommand("MS_Config", MS_ConfigCmd, NULL);
	CMD_RegisterCommand("MS_Status", MS_ConfigCmd, NULL);
}
void SHT3X_OnEverySecond()
{
	if (g_ms_pending_ota[0] != 0) {
		char ota_cmd[180];
		snprintf(ota_cmd, sizeof(ota_cmd), "ota_http %s", g_ms_pending_ota);
		g_ms_pending_ota[0] = 0;
		CMD_ExecuteCommand(ota_cmd, 0);
	}

	if (g_ms_stay_awake_s > 0) g_ms_stay_awake_s--;

	g_bat_timer_s++;
	if (g_bat_timer_s >= 60) {
		g_bat_timer_s = 0;
		merasense_read_battery();
	}

	if (g_ms_server_url[0] != 0 && Main_HasWiFiConnected()) {
		g_ms_push_timer_s++;
		if (!g_ms_boot_pushed && g_ms_push_timer_s >= 5) {
			g_ms_boot_pushed = true;
			merasense_push_now("boot");
		}
		else if (!g_ms_sleep_en && g_ms_push_timer_s >= 60) {
			merasense_push_now("timer");
		}
		if (g_ms_sleep_en && g_ms_boot_pushed && !g_ms_push_busy && g_ms_stay_awake_s <= 0 &&
			!Main_IsOpenAccessPointMode() && g_ms_pending_ota[0] == 0) {
			g_ms_sleep_grace_s++;
			if (g_ms_sleep_grace_s >= 5) {
				g_ms_sleep_grace_s = 0;
				merasense_enter_smart_sleep();
			}
		}
		else {
			g_ms_sleep_grace_s = 0;
		}
	}

	if (Main_IsOpenAccessPointMode() && !g_combo_blinking) {
		g_ap_blink_phase = !g_ap_blink_phase;
		bl55073_update(g_temp, g_humid);
	}

	if (g_sht_secondsUntilNextMeasurement <= 0) {
		if (g_shtper)
		{
			SHT3X_MeasurePercmd();
		}
		else
		{
			SHT3X_Measurecmd();
		}
		g_sht_secondsUntilNextMeasurement = g_sht_secondsBetweenMeasurements;
	}
	if (g_sht_secondsUntilNextMeasurement > 0) {
		g_sht_secondsUntilNextMeasurement--;
	}
}

static uint8_t g_sw1_deb = 0;
static uint8_t g_sw2_deb = 0;
static uint32_t g_sw1_ms = 0;
static uint32_t g_sw2_ms = 0;
static uint32_t g_combo_ms = 0;
static uint32_t g_combo_blink_ms = 0;
static bool g_combo_active = false;
static bool g_combo_done = false;

void SHT3X_RunQuickTick()
{
	uint32_t dt = (g_deltaTimeMS > 0 && g_deltaTimeMS <= 250) ? g_deltaTimeMS : 25;

	if (HAL_PIN_ReadDigitalInput(32)) { if (g_sw1_deb < 3) g_sw1_deb++; }
	else { g_sw1_deb = 0; }
	if (HAL_PIN_ReadDigitalInput(34)) { if (g_sw2_deb < 3) g_sw2_deb++; }
	else { g_sw2_deb = 0; }

	bool sw1_down = (g_sw1_deb >= 2);
	bool sw2_down = (g_sw2_deb >= 2);

	if (sw1_down && sw2_down) {
		g_combo_active = true;
		g_sw1_ms = 0;
		g_sw2_ms = 0;
		g_combo_ms += dt;

		if (g_combo_ms >= 1000 && !g_combo_done) {
			g_combo_blinking = true;
			g_combo_blink_ms += dt;
			if (g_combo_blink_ms >= 250) {
				g_combo_blink_ms = 0;
				g_wifi_blink_phase = !g_wifi_blink_phase;
				bl55073_update(g_temp, g_humid);
			}
		}
		if (g_combo_ms >= 5000 && !g_combo_done) {
			g_combo_done = true;
			merasense_wifi_reset_to_ap();
		}
		return;
	}

	if (!sw1_down && !sw2_down) {
		if (g_combo_blinking) {
			g_combo_blinking = false;
			bl55073_update(g_temp, g_humid);
		}
		if (!g_combo_active) {
			if (g_sw1_ms >= 30 && g_sw1_ms < 2000) {
				g_lcd_unit_f = !g_lcd_unit_f;
				bl55073_update(g_temp, g_humid);
				merasense_save_cfg();
				addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SW1(P32) release -> LCD unit %s", g_lcd_unit_f ? "F" : "C");
				merasense_push_now("sw1");
			}
			if (g_sw2_ms >= 30 && g_sw2_ms < 2000) {
				addLogAdv(LOG_INFO, LOG_FEATURE_SENSOR, "SW2(P34) release -> manual measure + bat + push");
				g_ms_stay_awake_s = 30;
				merasense_read_battery();
				SHT3X_Measurecmd();
				merasense_push_now("sw2");
			}
		}
		g_combo_active = false;
		g_combo_done = false;
		g_combo_ms = 0;
		g_combo_blink_ms = 0;
		g_sw1_ms = 0;
		g_sw2_ms = 0;
		return;
	}

	// Exactly one button is currently held down
	if (g_combo_blinking) {
		g_combo_blinking = false;
		bl55073_update(g_temp, g_humid);
	}
	if (!g_combo_active) {
		if (sw1_down) g_sw1_ms += dt;
		if (sw2_down) g_sw2_ms += dt;
	}
}

void SHT3X_AppendInformationToHTTPIndexPage(http_request_t* request, int bPreState)
{
	if(bPreState)
		return;
	hprintf255(request, "<h2>MeraSense (%s) Temp=%.1fC, Hum=%.1f%%, Bat=%d%% (%dmV)</h2>", g_is_sht4x ? "SHT4X" : "SHT3X", g_temp, g_humid, g_bat_pct, g_bat_mv);
	if (channel_humid == channel_temp) {
		hprintf255(request, "WARNING: You don't have configured target channels for temp and humid results, set the first and second channel index in Pins!");
	}
}
