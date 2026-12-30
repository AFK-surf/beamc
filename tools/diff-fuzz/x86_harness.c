/*
 * Native Linux x86-64 differential fuzzing batch harness for AFK-surf/beamc.
 *
 * Protocol (stdin -> stdout, one test case per line):
 *   Input:
 *     <id> <code_hex> <gpr0>..<gpr15> <xmm0>..<xmm15> <rflags_hex> <scratch256_hex>
 *   Output:
 *     OK <id> <code_base_hex> <gpr0>..<gpr15> <xmm0>..<xmm15> <rflags_hex> <scratch256_hex>
 *     FAULT <id> <signal_num>
 *
 * Special CLI flag:
 *   --print-base   prints "BASE <scratch_win_hex> <code_base_hex>" and exits 0.
 *
 * GPR ordering matches Intel / Mach numbering:
 *   0=RAX 1=RCX 2=RDX 3=RBX 4=RSP 5=RBP 6=RSI 7=RDI 8..15=R8..R15.
 * RFLAGS mask: 0x8D5 (CF=0x1, PF=0x4, ZF=0x40, SF=0x80, OF=0x800).
 * Scratch region: 128 KiB mapped at a fixed address; active 256-byte window is
 *   [scratch_win, scratch_win + 256) at offset +0x10000 inside the mapping so
 *   both negative and positive displacements land safely in mapped memory.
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

#define SCRATCH_MAP_SIZE  (128 * 1024)
#define SCRATCH_WIN_OFF   (64 * 1024)
#define SCRATCH_WIN_SIZE  256
#define CODE_PAGE_SIZE    4096
#define MAX_CODE_BYTES    2048
#define RFLAGS_MASK       0x8D5ULL

typedef struct {
    uint64_t gpr[16];
    uint64_t xmm[16];
    uint64_t rflags;
} X86RegState;

/* Globals accessed via RIP-relative addressing from the asm trampoline. */
X86RegState g_in __attribute__((aligned(16)));
X86RegState g_out __attribute__((aligned(16)));
uint64_t g_host_save[10] __attribute__((aligned(16)));
uint32_t g_host_mxcsr = 0x1F80;
uint32_t g_test_mxcsr = 0x1F80; /* Round-to-nearest-even, all exceptions masked, FTZ=0, DAZ=0 */
void *g_code_entry = NULL;

extern void x86_trampoline_enter(void);
extern void x86_trampoline_epilogue(void);

__asm__(
    ".text\n"
    ".globl x86_trampoline_enter\n"
    ".type x86_trampoline_enter, @function\n"
    "x86_trampoline_enter:\n"
    /* Save host callee-saved GPRs and RSP */
    "  movq %rbx, g_host_save+0(%rip)\n"
    "  movq %rbp, g_host_save+8(%rip)\n"
    "  movq %r12, g_host_save+16(%rip)\n"
    "  movq %r13, g_host_save+24(%rip)\n"
    "  movq %r14, g_host_save+32(%rip)\n"
    "  movq %r15, g_host_save+40(%rip)\n"
    "  movq %rsp, g_host_save+48(%rip)\n"
    /* Save host MXCSR and load default IEEE-754 MXCSR (0x1F80) */
    "  stmxcsr g_host_mxcsr(%rip)\n"
    "  ldmxcsr g_test_mxcsr(%rip)\n"
    /* Load XMM0..XMM15 low 64 bits (upper 64 bits zeroed by movq) */
    "  movq g_in+128(%rip), %xmm0\n"
    "  movq g_in+136(%rip), %xmm1\n"
    "  movq g_in+144(%rip), %xmm2\n"
    "  movq g_in+152(%rip), %xmm3\n"
    "  movq g_in+160(%rip), %xmm4\n"
    "  movq g_in+168(%rip), %xmm5\n"
    "  movq g_in+176(%rip), %xmm6\n"
    "  movq g_in+184(%rip), %xmm7\n"
    "  movq g_in+192(%rip), %xmm8\n"
    "  movq g_in+200(%rip), %xmm9\n"
    "  movq g_in+208(%rip), %xmm10\n"
    "  movq g_in+216(%rip), %xmm11\n"
    "  movq g_in+224(%rip), %xmm12\n"
    "  movq g_in+232(%rip), %xmm13\n"
    "  movq g_in+240(%rip), %xmm14\n"
    "  movq g_in+248(%rip), %xmm15\n"
    /* Load initial RFLAGS (CF/PF/ZF/SF/OF) using host stack */
    "  pushfq\n"
    "  popq %rax\n"
    "  andq $~0x8D5, %rax\n"
    "  movq g_in+256(%rip), %rcx\n"
    "  andq $0x8D5, %rcx\n"
    "  orq %rcx, %rax\n"
    "  pushq %rax\n"
    "  popfq\n"
    /* Load all 16 GPRs (including RSP) without modifying RFLAGS */
    "  movq g_in+0(%rip), %rax\n"
    "  movq g_in+8(%rip), %rcx\n"
    "  movq g_in+16(%rip), %rdx\n"
    "  movq g_in+24(%rip), %rbx\n"
    "  movq g_in+32(%rip), %rsp\n"
    "  movq g_in+40(%rip), %rbp\n"
    "  movq g_in+48(%rip), %rsi\n"
    "  movq g_in+56(%rip), %rdi\n"
    "  movq g_in+64(%rip), %r8\n"
    "  movq g_in+72(%rip), %r9\n"
    "  movq g_in+80(%rip), %r10\n"
    "  movq g_in+88(%rip), %r11\n"
    "  movq g_in+96(%rip), %r12\n"
    "  movq g_in+104(%rip), %r13\n"
    "  movq g_in+112(%rip), %r14\n"
    "  movq g_in+120(%rip), %r15\n"
    "  jmp *g_code_entry(%rip)\n"
    ".size x86_trampoline_enter, .-x86_trampoline_enter\n"
    "\n"
    ".globl x86_trampoline_epilogue\n"
    ".type x86_trampoline_epilogue, @function\n"
    "x86_trampoline_epilogue:\n"
    /* Save all 16 GPRs without touching RFLAGS */
    "  movq %rax, g_out+0(%rip)\n"
    "  movq %rcx, g_out+8(%rip)\n"
    "  movq %rdx, g_out+16(%rip)\n"
    "  movq %rbx, g_out+24(%rip)\n"
    "  movq %rsp, g_out+32(%rip)\n"
    "  movq %rbp, g_out+40(%rip)\n"
    "  movq %rsi, g_out+48(%rip)\n"
    "  movq %rdi, g_out+56(%rip)\n"
    "  movq %r8,  g_out+64(%rip)\n"
    "  movq %r9,  g_out+72(%rip)\n"
    "  movq %r10, g_out+80(%rip)\n"
    "  movq %r11, g_out+88(%rip)\n"
    "  movq %r12, g_out+96(%rip)\n"
    "  movq %r13, g_out+104(%rip)\n"
    "  movq %r14, g_out+112(%rip)\n"
    "  movq %r15, g_out+120(%rip)\n"
    /* Restore host RSP before pushfq (mov does not touch RFLAGS) */
    "  movq g_host_save+48(%rip), %rsp\n"
    "  pushfq\n"
    "  popq %rax\n"
    "  andq $0x8D5, %rax\n"
    "  movq %rax, g_out+256(%rip)\n"
    /* Save XMM0..XMM15 low 64 bits */
    "  movq %xmm0,  g_out+128(%rip)\n"
    "  movq %xmm1,  g_out+136(%rip)\n"
    "  movq %xmm2,  g_out+144(%rip)\n"
    "  movq %xmm3,  g_out+152(%rip)\n"
    "  movq %xmm4,  g_out+160(%rip)\n"
    "  movq %xmm5,  g_out+168(%rip)\n"
    "  movq %xmm6,  g_out+176(%rip)\n"
    "  movq %xmm7,  g_out+184(%rip)\n"
    "  movq %xmm8,  g_out+192(%rip)\n"
    "  movq %xmm9,  g_out+200(%rip)\n"
    "  movq %xmm10, g_out+208(%rip)\n"
    "  movq %xmm11, g_out+216(%rip)\n"
    "  movq %xmm12, g_out+224(%rip)\n"
    "  movq %xmm13, g_out+232(%rip)\n"
    "  movq %xmm14, g_out+240(%rip)\n"
    "  movq %xmm15, g_out+248(%rip)\n"
    /* Restore host MXCSR and callee-saved GPRs */
    "  ldmxcsr g_host_mxcsr(%rip)\n"
    "  movq g_host_save+0(%rip), %rbx\n"
    "  movq g_host_save+8(%rip), %rbp\n"
    "  movq g_host_save+16(%rip), %r12\n"
    "  movq g_host_save+24(%rip), %r13\n"
    "  movq g_host_save+32(%rip), %r14\n"
    "  movq g_host_save+40(%rip), %r15\n"
    "  ret\n"
    ".size x86_trampoline_epilogue, .-x86_trampoline_epilogue\n"
);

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
    void *p = mmap((void *)hint, size, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p != MAP_FAILED) return p;
    p = mmap(NULL, size, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) {
        perror("mmap");
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
    uint8_t *scratch_map = (uint8_t *)map_hint(0x20000000ULL, SCRATCH_MAP_SIZE, PROT_READ | PROT_WRITE);
    uint8_t *code_page = (uint8_t *)map_hint(0x21000000ULL, CODE_PAGE_SIZE, PROT_READ | PROT_WRITE);
    uint8_t *scratch_win = scratch_map + SCRATCH_WIN_OFF;

    if (argc >= 2 && strcmp(argv[1], "--print-base") == 0) {
        printf("BASE %016llx %016llx\n",
               (unsigned long long)(uintptr_t)scratch_win,
               (unsigned long long)(uintptr_t)code_page);
        return 0;
    }

    /* Alternate signal stack so faults while test RSP is arbitrary still recover cleanly. */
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

    /* Keep stdio buffers large for batch throughput. */
    static char line[8192];
    uint8_t code_buf[MAX_CODE_BYTES];
    uint64_t epilogue_addr = (uint64_t)(uintptr_t)&x86_trampoline_epilogue;
    g_code_entry = code_page;

    while (fgets(line, sizeof(line), stdin) != NULL) {
        char *saveptr = NULL;
        char *tok = strtok_r(line, " \t\r\n", &saveptr);
        if (!tok) continue;
        unsigned long long id = strtoull(tok, NULL, 10);

        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (code)\n"); return 2; }
        size_t code_len = 0;
        if (parse_hex_bytes(tok, code_buf, MAX_CODE_BYTES, &code_len) != 0) {
            fprintf(stderr, "bad code hex on id=%llu\n", id);
            return 2;
        }

        for (int i = 0; i < 16; i++) {
            tok = strtok_r(NULL, " \t\r\n", &saveptr);
            if (!tok) { fprintf(stderr, "malformed line (gpr %d)\n", i); return 2; }
            g_in.gpr[i] = strtoull(tok, NULL, 16);
        }
        for (int i = 0; i < 16; i++) {
            tok = strtok_r(NULL, " \t\r\n", &saveptr);
            if (!tok) { fprintf(stderr, "malformed line (xmm %d)\n", i); return 2; }
            g_in.xmm[i] = strtoull(tok, NULL, 16);
        }
        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (flags)\n"); return 2; }
        g_in.rflags = strtoull(tok, NULL, 16) & RFLAGS_MASK;

        tok = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok) { fprintf(stderr, "malformed line (scratch)\n"); return 2; }
        size_t scratch_len = 0;
        if (parse_hex_bytes(tok, scratch_win, SCRATCH_WIN_SIZE, &scratch_len) != 0 ||
            scratch_len != SCRATCH_WIN_SIZE) {
            fprintf(stderr, "bad scratch hex on id=%llu\n", id);
            return 2;
        }

        /* Write snippet + absolute RIP-relative indirect jmp to epilogue (14 bytes, no reg/flag clobber). */
        if (mprotect(code_page, CODE_PAGE_SIZE, PROT_READ | PROT_WRITE) != 0) {
            perror("mprotect RW");
            return 1;
        }
        memcpy(code_page, code_buf, code_len);
        /* FF 25 00 00 00 00 <8-byte addr> : jmp qword ptr [rip + 0] */
        uint8_t *tail = code_page + code_len;
        tail[0] = 0xFF; tail[1] = 0x25;
        tail[2] = 0x00; tail[3] = 0x00; tail[4] = 0x00; tail[5] = 0x00;
        memcpy(tail + 6, &epilogue_addr, 8);

        if (mprotect(code_page, CODE_PAGE_SIZE, PROT_READ | PROT_EXEC) != 0) {
            perror("mprotect RX");
            return 1;
        }

        int fault_sig = sigsetjmp(g_fault_jmp, 1);
        if (fault_sig == 0) {
            g_in_snippet = 1;
            x86_trampoline_enter();
            g_in_snippet = 0;

            printf("OK %llu %016llx", id, (unsigned long long)(uintptr_t)code_page);
            for (int i = 0; i < 16; i++) printf(" %016llx", (unsigned long long)g_out.gpr[i]);
            for (int i = 0; i < 16; i++) printf(" %016llx", (unsigned long long)g_out.xmm[i]);
            printf(" %04llx ", (unsigned long long)(g_out.rflags & RFLAGS_MASK));
            for (int i = 0; i < SCRATCH_WIN_SIZE; i++) printf("%02x", scratch_win[i]);
            putchar('\n');
        } else {
            printf("FAULT %llu %d\n", id, fault_sig);
        }
    }
    return 0;
}
