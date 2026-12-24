/* QEMU user-mode plugin (9.2, plugin API 4): writes one line for every transfer of control into or out of the
 * compiled code, on every thread, in the order they happen. crossing.py judges them; crossing.sh runs both.
 *   o <from> <to> <ctx> <return>   out: the last instruction executed there, the first one outside
 *   i <from> <to> <ctx>            in
 *   s <from> <number>              a system call made by an instruction of the compiled code
 *   # end ...                      the program ended (without it the record is not whole)
 * ctx is the register ctx= names (r15, x28) at the transfer, return the one ret= names (x30) or, without it, the word
 * rsp points to; addresses are the file's (load bias taken off).
 * Every translated block has a callback, so nothing executed goes unseen: a signal handler that interrupts the
 * compiled code is a transfer like any other. */
#include <glib.h>
#include <inttypes.h>
#include <qemu-plugin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

typedef struct { uint64_t start, last; bool in; } Block;
#define CPUS 4096
static Block *before[CPUS];
static uint64_t code_file, lo, hi, bias;
static const char *ctx_name, *ret_name; /* no ret_name: a call pushes the return address */
static struct qemu_plugin_register *ctx_reg, *ret_reg;
static FILE *out;
static GMutex lock;

static void stop(const char *why) { fprintf(stderr, "crossing.c: %s\n", why); abort(); }

static uint64_t word(GByteArray *b) {
    if (b->len != 8) stop("a word that is not 8 bytes");
    uint64_t v; memcpy(&v, b->data, 8); g_byte_array_set_size(b, 0);
    return v;
}

static uint64_t reg(struct qemu_plugin_register *r, GByteArray *b) {
    if (!r || qemu_plugin_read_register(r, b) != 8) stop("a register cannot be read");
    return word(b);
}

static void executed(unsigned int cpu, void *data) {
    Block *now = data;
    if (cpu >= CPUS) stop("too many threads");
    Block *was = before[cpu];
    before[cpu] = now;
    if (was ? was->in == now->in : !now->in) return;
    g_autoptr(GByteArray) b = g_byte_array_new();
    uint64_t ctx = reg(ctx_reg, b), ret = reg(ret_reg, b), from = was ? was->last - bias : 0;
    g_mutex_lock(&lock);
    if (now->in) fprintf(out, "i %" PRIx64 " %" PRIx64 " %" PRIx64 "\n", from, now->start - bias, ctx);
    else {
        if (!ret_name) {
            if (!qemu_plugin_read_memory_vaddr(ret, b, 8)) stop("the stack cannot be read");
            ret = word(b);
        }
        fprintf(out, "o %" PRIx64 " %" PRIx64 " %" PRIx64 " %" PRIx64 "\n", from, now->start - bias, ctx, ret - bias);
    }
    g_mutex_unlock(&lock);
}

static void started(qemu_plugin_id_t id, unsigned int cpu) {
    g_autoptr(GArray) all = qemu_plugin_get_registers();
    for (guint i = 0; i < all->len; i++) {
        qemu_plugin_reg_descriptor *d = &g_array_index(all, qemu_plugin_reg_descriptor, i);
        if (!strcmp(d->name, ctx_name)) ctx_reg = d->handle;
        if (!strcmp(d->name, ret_name ? ret_name : "rsp")) ret_reg = d->handle;
    }
}

static void translated(qemu_plugin_id_t id, struct qemu_plugin_tb *tb) {
    static gsize once;
    if (g_once_init_enter(&once)) {
        bias = qemu_plugin_start_code() - code_file;
        if (bias % 4096) stop("the load bias is not a whole number of pages");
        lo += bias; hi += bias;
        g_once_init_leave(&once, 1);
    }
    Block *b = g_new(Block, 1);
    b->start = qemu_plugin_tb_vaddr(tb);
    b->last = qemu_plugin_insn_vaddr(qemu_plugin_tb_get_insn(tb, qemu_plugin_tb_n_insns(tb) - 1));
    b->in = b->start >= lo && b->start < hi;
    /* a block that runs over an end of the range would hide a transfer */
    if (b->in != (b->last >= lo && b->last < hi)) stop("a block is half in the compiled code");
    qemu_plugin_register_vcpu_tb_exec_cb(tb, executed, QEMU_PLUGIN_CB_R_REGS, b);
}

static void called(qemu_plugin_id_t id, unsigned int cpu, int64_t number, uint64_t a1, uint64_t a2, uint64_t a3,
                   uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7, uint64_t a8) {
    if (cpu >= CPUS || !before[cpu] || !before[cpu]->in) return;
    g_mutex_lock(&lock);
    fprintf(out, "s %" PRIx64 " %" PRId64 "\n", before[cpu]->last - bias, number);
    g_mutex_unlock(&lock);
}

static void ended(qemu_plugin_id_t id, void *data) {
    g_mutex_lock(&lock);
    fprintf(out, "# end\n");
    fclose(out);
    out = fopen("/dev/null", "w");
    g_mutex_unlock(&lock);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info, int argc, char **argv) {
    for (int i = 0; i < argc; i++) {
        char *v = strchr(argv[i], '=');
        if (!v) return 1;
        v++;
        if (g_str_has_prefix(argv[i], "code=")) code_file = strtoull(v, NULL, 0);
        if (g_str_has_prefix(argv[i], "lo=")) lo = strtoull(v, NULL, 0);
        if (g_str_has_prefix(argv[i], "hi=")) hi = strtoull(v, NULL, 0);
        if (g_str_has_prefix(argv[i], "ctx=")) ctx_name = g_strdup(v);
        if (g_str_has_prefix(argv[i], "ret=")) ret_name = g_strdup(v);
        if (g_str_has_prefix(argv[i], "out=")) out = fopen(v, "w");
    }
    if (!out || !ctx_name || lo >= hi) return 1;
    qemu_plugin_register_vcpu_init_cb(id, started);
    qemu_plugin_register_vcpu_tb_trans_cb(id, translated);
    qemu_plugin_register_vcpu_syscall_cb(id, called);
    qemu_plugin_register_atexit_cb(id, ended, NULL);
    return 0;
}
