/*
 * Static Linux AArch64 differential fuzzing batch harness for AFK-surf/beamc
 * (cross-compiled with aarch64-linux-gnu-gcc -static and run under qemu-aarch64
 * or native AArch64 Linux).
 *
 * Protocol (stdin -> stdout, one test case per line):
 *   Input:
 *     <id> <save_reg:17|18> <code_hex> <x0>..<x30> <sp> <d0>..<d31> <nzcv_hex> <scratch256_hex>
 *   Output:
 *     OK <id> <code_base_hex> <x0>..<x30> <sp> <d0>..<d31> <nzcv_hex> <scratch256_hex>
 *     FAULT <id> <signal_num>
 *
 * Special CLI flag:
 *   --print-base   prints "BASE <scratch_win_hex> <code_base_hex> <ctx_addr_hex>" and exits 0.
 *
 * Note: x[save_reg] is initialized to &g_ctx (reported as <ctx_addr_hex>) so the epilogue
 * can save all 31 GPRs + SP + NZCV + D0..D31 without clobbering SP or flags.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#ifndef MAP_FIXED_NOREPLACE
/* Not on macOS (Apple silicon, run natively with --a64-native): the address is then a hint. */
#define MAP_FIXED_NOREPLACE 0
#endif

#define SCRATCH_MAP_SIZE  (128 * 1024)
#define SCRATCH_WIN_OFF   (64 * 1024)
#define SCRATCH_WIN_SIZE  256
#define CODE_PAGE_SIZE    8192
#define MAX_CODE_BYTES    2048
#define NZCV_MASK         0xF0000000ULL

#define PROLOGUE_18_OFF   0x1000
#define EPILOGUE_18_OFF   0x1400
#define PROLOGUE_17_OFF   0x1800
#define EPILOGUE_17_OFF   0x1C00

typedef struct {
    uint64_t x[31];     /* offset   0..247 */
    uint64_t sp;        /* offset 248 */
    uint64_t nzcv;      /* offset 256 */
    uint64_t d[32];     /* offset 264..519 */
} A64RegState;

typedef struct {
    A64RegState in;         /* offset    0..519 */
    A64RegState out;        /* offset  520..1039 */
    uint64_t host_x[12];    /* offset 1040..1135 (x19..x30) */
    uint64_t host_sp;       /* offset 1136 */
    uint64_t host_fpcr;     /* offset 1144 */
    uint64_t host_d[8];     /* offset 1152..1215 (d8..d15) */
} A64Ctx;

#ifdef __APPLE__
/* macOS (native runs, --a64-native): executables are always position-independent and the low
   4 GiB is __PAGEZERO, so the context, scratch window and code page are mapped at fixed high
   addresses; every harness process then reports the same addresses, as the Lean runner needs. */
#define SCRATCH_HINT 0x10000000000ULL
#define CODE_HINT    0x10001000000ULL
#define CTX_HINT     0x10002000000ULL
#define HINT_FLAGS   MAP_FIXED
static A64Ctx *g_ctxp;
#define g_ctx (*g_ctxp)
#else
#define SCRATCH_HINT 0x20000000ULL
#define CODE_HINT    0x21000000ULL
#define HINT_FLAGS   MAP_FIXED_NOREPLACE
static A64Ctx g_ctx __attribute__((aligned(64)));
#endif

static inline uint32_t enc_ldr_x(uint32_t rt, uint32_t rn, uint32_t off) {
    return 0xF9400000U | ((off >> 3) << 10) | (rn << 5) | rt;
}
static inline uint32_t enc_str_x(uint32_t rt, uint32_t rn, uint32_t off) {
    return 0xF9000000U | ((off >> 3) << 10) | (rn << 5) | rt;
}
static inline uint32_t enc_ldr_d(uint32_t rt, uint32_t rn, uint32_t off) {
    return 0xFD400000U | ((off >> 3) << 10) | (rn << 5) | rt;
}
static inline uint32_t enc_str_d(uint32_t rt, uint32_t rn, uint32_t off) {
    return 0xFD000000U | ((off >> 3) << 10) | (rn << 5) | rt;
}
static inline uint32_t enc_mov_x(uint32_t rd, uint32_t rm) {
    return 0xAA0003E0U | (rm << 16) | rd;
}
static inline uint32_t enc_mov_from_sp(uint32_t rd) {
    return 0x910003E0U | rd;
}
static inline uint32_t enc_mov_to_sp(uint32_t rn) {
    return 0x9100001FU | (rn << 5);
}
static inline uint32_t enc_mrs_nzcv(uint32_t rt) { return 0xD53B4200U | rt; }
static inline uint32_t enc_msr_nzcv(uint32_t rt) { return 0xD51B4200U | rt; }
static inline uint32_t enc_mrs_fpcr(uint32_t rt) { return 0xD53B4400U | rt; }
static inline uint32_t enc_msr_fpcr(uint32_t rt) { return 0xD51B4400U | rt; }
static inline uint32_t enc_b(int32_t byte_delta) {
    return 0x14000000U | (((uint32_t)(byte_delta >> 2)) & 0x03FFFFFFU);
}
static inline uint32_t enc_ret(void) { return 0xD65F03C0U; }

static void build_trampoline(uint8_t *code_page, uint32_t save_reg,
                             uint32_t pro_off, uint32_t epi_off) {
    uint32_t *p = (uint32_t *)(code_page + pro_off);
    uint32_t *start = p;

    /* x0 = &g_ctx; move into save_reg */
    *p++ = enc_mov_x(save_reg, 0);
    /* Save host x19..x30 */
    for (uint32_t r = 19; r <= 30; r++) {
        *p++ = enc_str_x(r, save_reg, 1040 + (r - 19) * 8);
    }
    /* Save host SP and FPCR */
    *p++ = enc_mov_from_sp(1);
    *p++ = enc_str_x(1, save_reg, 1136);
    *p++ = enc_mrs_fpcr(1);
    *p++ = enc_str_x(1, save_reg, 1144);
    /* Save host d8..d15 */
    for (uint32_t r = 8; r <= 15; r++) {
        *p++ = enc_str_d(r, save_reg, 1152 + (r - 8) * 8);
    }
    /* Set default IEEE-754 FPCR = 0 (RN, no FTZ/DN, all traps masked) */
    *p++ = enc_msr_fpcr(31);
    /* Load test D0..D31 */
    for (uint32_t r = 0; r < 32; r++) {
        *p++ = enc_ldr_d(r, save_reg, 264 + r * 8);
    }
    /* Load test SP and NZCV */
    *p++ = enc_ldr_x(1, save_reg, 248);
    *p++ = enc_mov_to_sp(1);
    *p++ = enc_ldr_x(1, save_reg, 256);
    *p++ = enc_msr_nzcv(1);
    /* Load test X0..X30 except save_reg */
    for (uint32_t r = 0; r < 31; r++) {
        if (r == save_reg) continue;
        *p++ = enc_ldr_x(r, save_reg, r * 8);
    }
    /* Jump to offset 0x0000 (snippet start) without touching any register or NZCV */
    int32_t cur_off = (int32_t)(pro_off + (uint32_t)((p - start) * 4));
    *p++ = enc_b(-cur_off);

    /* Epilogue */
    uint32_t *e = (uint32_t *)(code_page + epi_off);
    /* Save test X0..X30 (does not touch NZCV) */
    for (uint32_t r = 0; r < 31; r++) {
        *e++ = enc_str_x(r, save_reg, 520 + r * 8);
    }
    /* Save test SP (add x0, sp, #0 does not touch NZCV) */
    *e++ = enc_mov_from_sp(0);
    *e++ = enc_str_x(0, save_reg, 768);
    /* Save test NZCV */
    *e++ = enc_mrs_nzcv(0);
    *e++ = enc_str_x(0, save_reg, 776);
    /* Save test D0..D31 */
    for (uint32_t r = 0; r < 32; r++) {
        *e++ = enc_str_d(r, save_reg, 784 + r * 8);
    }
    /* Restore host d8..d15, FPCR, SP, x19..x30 */
    for (uint32_t r = 8; r <= 15; r++) {
        *e++ = enc_ldr_d(r, save_reg, 1152 + (r - 8) * 8);
    }
    *e++ = enc_ldr_x(0, save_reg, 1144);
    *e++ = enc_msr_fpcr(0);
    *e++ = enc_ldr_x(0, save_reg, 1136);
    *e++ = enc_mov_to_sp(0);
    for (uint32_t r = 19; r <= 30; r++) {
        *e++ = enc_ldr_x(r, save_reg, 1040 + (r - 19) * 8);
    }
    *e++ = enc_ret();
}

static sigjmp_buf g_fault_jmp;
static volatile sig_atomic_t g_in_snippet = 0;

static void fault_handler(int sig) {
    if (g_in_snippet) {
        g_in_snippet = 0;
        siglongjmp(g_fault_jmp, sig);
    }
    _exit(128 + sig);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_hex_bytes(const char *s, uint8_t *out, size_t max_len, size_t *out_len) {
    size_t n = strlen(s);
    if (n % 2 != 0 || n / 2 > max_len) return -1;
    for (size_t i = 0; i < n / 2; i++) {
        int hi = hex_nibble(s[2 * i]);
        int lo = hex_nibble(s[2 * i + 1]);
        if (hi < 0 || lo < 0) return -1;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    *out_len = n / 2;
    return 0;
}

static void *map_hint(uintptr_t hint, size_t size, int prot) {
    void *p = mmap((void *)hint, size, prot, MAP_PRIVATE | MAP_ANONYMOUS | HINT_FLAGS, -1, 0);
    if (p != MAP_FAILED) return p;
    p = mmap(NULL, size, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) {
        perror("mmap");
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
#ifdef __APPLE__
    g_ctxp = (A64Ctx *)map_hint(CTX_HINT, 16384, PROT_READ | PROT_WRITE);
#endif
    uint8_t *scratch_map = (uint8_t *)map_hint(SCRATCH_HINT, SCRATCH_MAP_SIZE, PROT_READ | PROT_WRITE);
    uint8_t *code_page = (uint8_t *)map_hint(CODE_HINT, CODE_PAGE_SIZE, PROT_READ | PROT_WRITE);
    uint8_t *scratch_win = scratch_map + SCRATCH_WIN_OFF;

    if (argc >= 2 && strcmp(argv[1], "--print-base") == 0) {
        printf("BASE %016llx %016llx %016llx\n",
               (unsigned long long)(uintptr_t)scratch_win,
               (unsigned long long)(uintptr_t)code_page,
               (unsigned long long)(uintptr_t)&g_ctx);
        return 0;
    }

    build_trampoline(code_page, 18, PROLOGUE_18_OFF, EPILOGUE_18_OFF);
    build_trampoline(code_page, 17, PROLOGUE_17_OFF, EPILOGUE_17_OFF);

    static uint8_t sig_stack[65536];
    stack_t ss;
    ss.ss_sp = sig_stack;
    ss.ss_size = sizeof(sig_stack);
    ss.ss_flags = 0;
    if (sigaltstack(&ss, NULL) != 0) {
        perror("sigaltstack");
        return 1;
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = fault_handler;
    sa.sa_flags = SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);

    static char line[16384];
    uint8_t code_buf[MAX_CODE_BYTES];

    typedef void (*EnterFn)(A64Ctx *);
    EnterFn enter18 = (EnterFn)(code_page + PROLOGUE_18_OFF);
    EnterFn enter17 = (EnterFn)(code_page + PROLOGUE_17_OFF);

    while (fgets(line, sizeof(line), stdin) != NULL) {
        char *saveptr = NULL;
        char *tok = strtok_r(line, " \t\r\n", &saveptr);
        if (!tok) continue;
        unsigned long long id = strtoull(tok, NULL, 10);

        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (save_reg)\n"); return 2; }
        int save_reg = atoi(tok);
        if (save_reg != 17 && save_reg != 18) {
            fprintf(stderr, "bad save_reg %d\n", save_reg);
            return 2;
        }

        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (code)\n"); return 2; }
        size_t code_len = 0;
        if (parse_hex_bytes(tok, code_buf, MAX_CODE_BYTES, &code_len) != 0 || (code_len % 4) != 0) {
            fprintf(stderr, "bad code hex on id=%llu\n", id);
            return 2;
        }

        for (int i = 0; i < 31; i++) {
            tok = strtok_r(NULL, " \t\r\n", &saveptr);
            if (!tok) { fprintf(stderr, "malformed line (x %d)\n", i); return 2; }
            g_ctx.in.x[i] = strtoull(tok, NULL, 16);
        }
        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (sp)\n"); return 2; }
        g_ctx.in.sp = strtoull(tok, NULL, 16);

        for (int i = 0; i < 32; i++) {
            tok = strtok_r(NULL, " \t\r\n", &saveptr);
            if (!tok) { fprintf(stderr, "malformed line (d %d)\n", i); return 2; }
            g_ctx.in.d[i] = strtoull(tok, NULL, 16);
        }
        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (nzcv)\n"); return 2; }
        g_ctx.in.nzcv = strtoull(tok, NULL, 16) & NZCV_MASK;

        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (scratch)\n"); return 2; }
        size_t scratch_len = 0;
        if (parse_hex_bytes(tok, scratch_win, SCRATCH_WIN_SIZE, &scratch_len) != 0 ||
            scratch_len != SCRATCH_WIN_SIZE) {
            fprintf(stderr, "bad scratch hex on id=%llu\n", id);
            return 2;
        }

        if (mprotect(code_page, CODE_PAGE_SIZE, PROT_READ | PROT_WRITE) != 0) {
            perror("mprotect RW");
            return 1;
        }
        memcpy(code_page, code_buf, code_len);
        uint32_t epi_off = (save_reg == 18) ? EPILOGUE_18_OFF : EPILOGUE_17_OFF;
        uint32_t tail_branch = enc_b((int32_t)epi_off - (int32_t)code_len);
        memcpy(code_page + code_len, &tail_branch, 4);
        __builtin___clear_cache((char *)code_page, (char *)(code_page + code_len + 4));

        if (mprotect(code_page, CODE_PAGE_SIZE, PROT_READ | PROT_EXEC) != 0) {
            perror("mprotect RX");
            return 1;
        }

        int fault_sig = sigsetjmp(g_fault_jmp, 1);
        if (fault_sig == 0) {
            g_in_snippet = 1;
            if (save_reg == 18) enter18(&g_ctx); else enter17(&g_ctx);
            g_in_snippet = 0;

            printf("OK %llu %016llx", id, (unsigned long long)(uintptr_t)code_page);
            for (int i = 0; i < 31; i++) printf(" %016llx", (unsigned long long)g_ctx.out.x[i]);
            printf(" %016llx", (unsigned long long)g_ctx.out.sp);
            for (int i = 0; i < 32; i++) printf(" %016llx", (unsigned long long)g_ctx.out.d[i]);
            printf(" %08llx ", (unsigned long long)(g_ctx.out.nzcv & NZCV_MASK));
            for (int i = 0; i < SCRATCH_WIN_SIZE; i++) printf("%02x", scratch_win[i]);
            putchar('\n');
        } else {
            printf("FAULT %llu %d\n", id, fault_sig);
        }
    }
    return 0;
}
