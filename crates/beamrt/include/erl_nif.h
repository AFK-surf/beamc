/*
 * erl_nif.h — OTP 29 NIF C API (ERL_NIF 2.18) for the beamc AOT runtime (beamrt).
 *
 * Source- and binary-compatible with the stock OTP 29 header for LP64
 * Linux x86-64, Linux AArch64 and macOS AArch64: identical struct layouts,
 * enum values, function signatures and ERL_NIF_INIT entry point. NIF libraries
 * built against either header load into beamrt (dynamic `dlopen` `.so` via
 * nif_init, or static `.a` via <lib>_nif_init + beamrt_register_static_nif).
 *
 * Copyright (c) 2026 AFK AI, Inc. Licensed under the MIT License.
 * Wasm static NIFs use 64-bit terms with 32-bit pointers, long and size_t.
 * With no Wasm C sysroot, Clang's -nostdlibinc selects its own target headers.
 * Interface names and layouts follow Erlang/OTP's erl_nif.h (Apache-2.0).
 */
#ifndef __ERL_NIF_H__
#define __ERL_NIF_H__

#include <stddef.h>
#include <stdint.h>
#include <stdarg.h>

#if defined(__wasm32__) && !__has_include(<stdio.h>)
typedef struct beamrt_nif_file FILE;
#else
#  include <stdio.h>
#  include <string.h>
#endif

#if defined(__wasm32__) && !__has_include(<sys/uio.h>)
struct iovec {
    void *iov_base;
    size_t iov_len;
};
#else
#  include <sys/types.h>
#  include <sys/uio.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ERL_NIF_MAJOR_VERSION 2
#define ERL_NIF_MINOR_VERSION 18
#define ERL_NIF_MIN_ERTS_VERSION "erts-14.0"
#define ERL_NIF_MIN_REQUIRED_MAJOR_VERSION_ON_LOAD 2
#define ERL_NIF_VM_VARIANT "beam.vanilla"

#ifndef SIZEOF_LONG
#  if defined(__wasm32__)
#    define SIZEOF_LONG 4
#  else
#    define SIZEOF_LONG 8
#  endif
#endif

/* Like OTP: 64-bit integers are `long` on LP64 targets, so `enif_get_int64` can map to
 * `enif_get_long` (Darwin's int64_t is `long long`, a distinct pointer type). */
#if SIZEOF_LONG == 8
typedef unsigned long ErlNapiUInt64;
typedef long ErlNapiSInt64;
#else
typedef uint64_t ErlNapiUInt64;
typedef int64_t ErlNapiSInt64;
#endif
typedef unsigned long ErlNapiUInt;
typedef long ErlNapiSInt;

typedef ErlNapiUInt64 ErlNifUInt64;
typedef ErlNapiSInt64 ErlNifSInt64;
typedef ErlNapiUInt ErlNifUInt;
typedef ErlNapiSInt ErlNifSInt;

#if defined(__LP64__) || defined(_LP64)
typedef ErlNifUInt ERL_NIF_TERM;
#elif defined(__wasm32__)
typedef uint64_t ERL_NIF_TERM;
#else
#  error "beamrt supports x86-64, AArch64 and wasm32"
#endif
typedef ERL_NIF_TERM ERL_NIF_UINT;

typedef ErlNifSInt64 ErlNifTime;
#define ERL_NIF_TIME_ERROR ((ErlNifSInt64) INT64_MIN)

typedef enum {
    ERL_NIF_SEC  = 0,
    ERL_NIF_MSEC = 1,
    ERL_NIF_USEC = 2,
    ERL_NIF_NSEC = 3
} ErlNifTimeUnit;

struct enif_environment_t;
typedef struct enif_environment_t ErlNifEnv;

typedef struct enif_func_t {
    const char* name;
    unsigned arity;
    ERL_NIF_TERM (*fptr)(ErlNifEnv* env, int argc, const ERL_NIF_TERM argv[]);
    unsigned flags;
} ErlNifFunc;

typedef struct enif_entry_t {
    int major;
    int minor;
    const char* name;
    int num_of_funcs;
    ErlNifFunc* funcs;
    int  (*load)   (ErlNifEnv*, void** priv_data, ERL_NIF_TERM load_info);
    int  (*reload) (ErlNifEnv*, void** priv_data, ERL_NIF_TERM load_info);
    int  (*upgrade)(ErlNifEnv*, void** priv_data, void** old_priv_data, ERL_NIF_TERM load_info);
    void (*unload) (ErlNifEnv*, void* priv_data);
    const char* vm_variant;               /* 2.1  */
    unsigned options;                     /* 2.7  */
    size_t sizeof_ErlNifResourceTypeInit; /* 2.12 */
    const char* min_erts;                 /* 2.14 */
} ErlNifEntry;

typedef struct {
    size_t size;
    unsigned char* data;
    void* ref_bin;      /* internal */
    void* __spare__[2]; /* internal */
} ErlNifBinary;

typedef int ErlNifEvent;

#define ERL_NIF_SELECT_STOP_CALLED     (1 << 0)
#define ERL_NIF_SELECT_STOP_SCHEDULED  (1 << 1)
#define ERL_NIF_SELECT_INVALID_EVENT   (1 << 2)
#define ERL_NIF_SELECT_FAILED          (1 << 3)
#define ERL_NIF_SELECT_READ_CANCELLED  (1 << 4)
#define ERL_NIF_SELECT_WRITE_CANCELLED (1 << 5)
#define ERL_NIF_SELECT_ERROR_CANCELLED (1 << 6)
#define ERL_NIF_SELECT_NOTSUP          (1 << 7)

typedef enum {
    ERL_NIF_RT_CREATE = 1,
    ERL_NIF_RT_TAKEOVER = 2
} ErlNifResourceFlags;

typedef enum {
    ERL_NIF_LATIN1 = 1,
    ERL_NIF_UTF8 = 2
} ErlNifCharEncoding;

typedef struct { ERL_NIF_TERM pid; } ErlNifPid;
typedef struct { ERL_NIF_TERM port_id; } ErlNifPort;
/* Opaque monitor token shared with the runtime. */
typedef struct { unsigned char data[32]; } ErlDrvMonitor;
typedef ErlDrvMonitor ErlNifMonitor;

typedef void ErlNifOnHaltCallback(void *priv_data);
typedef void ErlNifOnUnloadThreadCallback(void *priv_data);

typedef struct enif_resource_type_t ErlNifResourceType;
typedef void ErlNifResourceDtor(ErlNifEnv*, void*);
typedef void ErlNifResourceStop(ErlNifEnv*, void*, ErlNifEvent, int is_direct_call);
typedef void ErlNifResourceDown(ErlNifEnv*, void*, ErlNifPid*, ErlNifMonitor*);
typedef void ErlNifResourceDynCall(ErlNifEnv*, void* obj, void* call_data);

typedef struct {
    ErlNifResourceDtor* dtor;
    ErlNifResourceStop* stop;
    ErlNifResourceDown* down;
    int members;
    ErlNifResourceDynCall* dyncall;
} ErlNifResourceTypeInit;

typedef struct {
    int driver_major_version;
    int driver_minor_version;
    char *erts_version;
    char *otp_release;
    int thread_support;
    int smp_support;
    int async_threads;
    int scheduler_threads;
    int nif_major_version;
    int nif_minor_version;
    int dirty_scheduler_support;
} ErlDrvSysInfo;
typedef ErlDrvSysInfo ErlNifSysInfo;

typedef struct { int suggested_stack_size; } ErlDrvThreadOpts;
typedef ErlDrvThreadOpts ErlNifThreadOpts;

typedef struct ErlDrvTid_ *ErlNifTid;
typedef struct ErlDrvMutex_ ErlNifMutex;
typedef struct ErlDrvCond_ ErlNifCond;
typedef struct ErlDrvRWLock_ ErlNifRWLock;
typedef int ErlNifTSDKey;

typedef enum {
    ERL_DIRTY_JOB_CPU_BOUND = 1,
    ERL_DIRTY_JOB_IO_BOUND  = 2
} ErlDirtyJobFlags;

typedef enum {
    ERL_NIF_DIRTY_JOB_CPU_BOUND = ERL_DIRTY_JOB_CPU_BOUND,
    ERL_NIF_DIRTY_JOB_IO_BOUND  = ERL_DIRTY_JOB_IO_BOUND
} ErlNifDirtyTaskFlags;

enum ErlNifSelectFlags {
    ERL_NIF_SELECT_READ       = (1 << 0),
    ERL_NIF_SELECT_WRITE      = (1 << 1),
    ERL_NIF_SELECT_STOP       = (1 << 2),
    ERL_NIF_SELECT_CANCEL     = (1 << 3),
    ERL_NIF_SELECT_CUSTOM_MSG = (1 << 4),
    ERL_NIF_SELECT_ERROR      = (1 << 5)
};

typedef struct {
    ERL_NIF_TERM map;
    ERL_NIF_UINT size;
    ERL_NIF_UINT idx;
    union {
        struct { ERL_NIF_TERM *ks; ERL_NIF_TERM *vs; } flat;
        struct { struct ErtsDynamicWStack_* wstack; ERL_NIF_TERM* kv; } hash;
    } u;
    void* __spare__[2];
} ErlNifMapIterator;

typedef enum {
    ERL_NIF_MAP_ITERATOR_FIRST = 1,
    ERL_NIF_MAP_ITERATOR_LAST = 2,
    ERL_NIF_MAP_ITERATOR_HEAD = ERL_NIF_MAP_ITERATOR_FIRST,
    ERL_NIF_MAP_ITERATOR_TAIL = ERL_NIF_MAP_ITERATOR_LAST
} ErlNifMapIteratorEntry;

typedef enum {
    ERL_NIF_UNIQUE_POSITIVE = (1 << 0),
    ERL_NIF_UNIQUE_MONOTONIC = (1 << 1)
} ErlNifUniqueInteger;

typedef enum {
    ERL_NIF_BIN2TERM_SAFE = 0x20000000
} ErlNifBinaryToTerm;

typedef enum {
    ERL_NIF_INTERNAL_HASH = 1,
    ERL_NIF_PHASH2 = 2
} ErlNifHash;

typedef struct iovec SysIOVec;

#define ERL_NIF_IOVEC_SIZE 16
typedef struct erl_nif_io_vec {
    int iovcnt;
    size_t size;
    SysIOVec *iov;
    void **ref_bins;
    int flags;
    SysIOVec small_iov[ERL_NIF_IOVEC_SIZE];
    void *small_ref_bin[ERL_NIF_IOVEC_SIZE];
} ErlNifIOVec;

typedef struct erts_io_queue ErlNifIOQueue;

typedef enum {
    ERL_NIF_IOQ_NORMAL = 1
} ErlNifIOQueueOpts;

typedef enum {
    ERL_NIF_TERM_TYPE_ATOM = 1,
    ERL_NIF_TERM_TYPE_BITSTRING = 2,
    ERL_NIF_TERM_TYPE_FLOAT = 3,
    ERL_NIF_TERM_TYPE_FUN = 4,
    ERL_NIF_TERM_TYPE_INTEGER = 5,
    ERL_NIF_TERM_TYPE_LIST = 6,
    ERL_NIF_TERM_TYPE_MAP = 7,
    ERL_NIF_TERM_TYPE_PID = 8,
    ERL_NIF_TERM_TYPE_PORT = 9,
    ERL_NIF_TERM_TYPE_REFERENCE = 10,
    ERL_NIF_TERM_TYPE_TUPLE = 11,
    ERL_NIF_TERM_TYPE__MISSING_DEFAULT_CASE__READ_THE_MANUAL = -1
} ErlNifTermType;

#define ERL_NIF_THR_UNDEFINED 0
#define ERL_NIF_THR_NORMAL_SCHEDULER 1
#define ERL_NIF_THR_DIRTY_CPU_SCHEDULER 2
#define ERL_NIF_THR_DIRTY_IO_SCHEDULER 3

typedef enum {
    ERL_NIF_OPT_DELAY_HALT = 1,
    ERL_NIF_OPT_ON_HALT = 2,
    ERL_NIF_OPT_ON_UNLOAD_THREAD = 3
} ErlNifOption;

#define ERL_NIF_API extern __attribute__((visibility("default")))

/* ---- The 180 enif_* functions exported by beamrt ---------------------- */
ERL_NIF_API void* enif_priv_data(ErlNifEnv*);
ERL_NIF_API void* enif_alloc(size_t size);
ERL_NIF_API void enif_free(void* ptr);
ERL_NIF_API int enif_is_atom(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_is_binary(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_is_ref(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_inspect_binary(ErlNifEnv*, ERL_NIF_TERM bin_term, ErlNifBinary* bin);
ERL_NIF_API int enif_alloc_binary(size_t size, ErlNifBinary* bin);
ERL_NIF_API int enif_realloc_binary(ErlNifBinary* bin, size_t size);
ERL_NIF_API void enif_release_binary(ErlNifBinary* bin);
ERL_NIF_API int enif_get_int(ErlNifEnv*, ERL_NIF_TERM term, int* ip);
ERL_NIF_API int enif_get_ulong(ErlNifEnv*, ERL_NIF_TERM term, unsigned long* ip);
ERL_NIF_API int enif_get_double(ErlNifEnv*, ERL_NIF_TERM term, double* dp);
ERL_NIF_API int enif_get_list_cell(ErlNifEnv* env, ERL_NIF_TERM term, ERL_NIF_TERM* head, ERL_NIF_TERM* tail);
ERL_NIF_API int enif_get_tuple(ErlNifEnv* env, ERL_NIF_TERM tpl, int* arity, const ERL_NIF_TERM** array);
ERL_NIF_API int enif_is_identical(ERL_NIF_TERM lhs, ERL_NIF_TERM rhs);
ERL_NIF_API int enif_compare(ERL_NIF_TERM lhs, ERL_NIF_TERM rhs);
ERL_NIF_API ERL_NIF_TERM enif_make_binary(ErlNifEnv* env, ErlNifBinary* bin);
ERL_NIF_API ERL_NIF_TERM enif_make_badarg(ErlNifEnv* env);
ERL_NIF_API ERL_NIF_TERM enif_make_int(ErlNifEnv* env, int i);
ERL_NIF_API ERL_NIF_TERM enif_make_ulong(ErlNifEnv* env, unsigned long i);
ERL_NIF_API ERL_NIF_TERM enif_make_double(ErlNifEnv* env, double d);
ERL_NIF_API ERL_NIF_TERM enif_make_atom(ErlNifEnv* env, const char* name);
ERL_NIF_API int enif_make_existing_atom(ErlNifEnv* env, const char* name, ERL_NIF_TERM* atom, ErlNifCharEncoding);
ERL_NIF_API ERL_NIF_TERM enif_make_tuple(ErlNifEnv* env, unsigned cnt, ...);
ERL_NIF_API ERL_NIF_TERM enif_make_list(ErlNifEnv* env, unsigned cnt, ...);
ERL_NIF_API ERL_NIF_TERM enif_make_list_cell(ErlNifEnv* env, ERL_NIF_TERM car, ERL_NIF_TERM cdr);
ERL_NIF_API ERL_NIF_TERM enif_make_string(ErlNifEnv* env, const char* string, ErlNifCharEncoding);
ERL_NIF_API ERL_NIF_TERM enif_make_ref(ErlNifEnv* env);
ERL_NIF_API ErlNifMutex* enif_mutex_create(char *name);
ERL_NIF_API void enif_mutex_destroy(ErlNifMutex *mtx);
ERL_NIF_API int enif_mutex_trylock(ErlNifMutex *mtx);
ERL_NIF_API void enif_mutex_lock(ErlNifMutex *mtx);
ERL_NIF_API void enif_mutex_unlock(ErlNifMutex *mtx);
ERL_NIF_API ErlNifCond* enif_cond_create(char *name);
ERL_NIF_API void enif_cond_destroy(ErlNifCond *cnd);
ERL_NIF_API void enif_cond_signal(ErlNifCond *cnd);
ERL_NIF_API void enif_cond_broadcast(ErlNifCond *cnd);
ERL_NIF_API void enif_cond_wait(ErlNifCond *cnd, ErlNifMutex *mtx);
ERL_NIF_API ErlNifRWLock* enif_rwlock_create(char *name);
ERL_NIF_API void enif_rwlock_destroy(ErlNifRWLock *rwlck);
ERL_NIF_API int enif_rwlock_tryrlock(ErlNifRWLock *rwlck);
ERL_NIF_API void enif_rwlock_rlock(ErlNifRWLock *rwlck);
ERL_NIF_API void enif_rwlock_runlock(ErlNifRWLock *rwlck);
ERL_NIF_API int enif_rwlock_tryrwlock(ErlNifRWLock *rwlck);
ERL_NIF_API void enif_rwlock_rwlock(ErlNifRWLock *rwlck);
ERL_NIF_API void enif_rwlock_rwunlock(ErlNifRWLock *rwlck);
ERL_NIF_API int enif_tsd_key_create(char *name, ErlNifTSDKey *key);
ERL_NIF_API void enif_tsd_key_destroy(ErlNifTSDKey key);
ERL_NIF_API void enif_tsd_set(ErlNifTSDKey key, void *data);
ERL_NIF_API void* enif_tsd_get(ErlNifTSDKey key);
ERL_NIF_API ErlNifThreadOpts* enif_thread_opts_create(char *name);
ERL_NIF_API void enif_thread_opts_destroy(ErlNifThreadOpts *opts);
ERL_NIF_API int enif_thread_create(char *name,ErlNifTid *tid,void * (*func)(void *),void *args,ErlNifThreadOpts *opts);
ERL_NIF_API ErlNifTid enif_thread_self(void);
ERL_NIF_API int enif_equal_tids(ErlNifTid tid1, ErlNifTid tid2);
ERL_NIF_API void enif_thread_exit(void *resp);
ERL_NIF_API int enif_thread_join(ErlNifTid, void **respp);
ERL_NIF_API void* enif_realloc(void* ptr, size_t size);
ERL_NIF_API void enif_system_info(ErlNifSysInfo *sip, size_t si_size);
ERL_NIF_API int enif_fprintf(FILE* filep, const char *format, ...);
ERL_NIF_API int enif_inspect_iolist_as_binary(ErlNifEnv*, ERL_NIF_TERM term, ErlNifBinary* bin);
ERL_NIF_API ERL_NIF_TERM enif_make_sub_binary(ErlNifEnv*, ERL_NIF_TERM bin_term, size_t pos, size_t size);
ERL_NIF_API int enif_get_string(ErlNifEnv*, ERL_NIF_TERM list, char* buf, unsigned len, ErlNifCharEncoding);
ERL_NIF_API int enif_get_atom(ErlNifEnv*, ERL_NIF_TERM atom, char* buf, unsigned len, ErlNifCharEncoding);
ERL_NIF_API int enif_is_fun(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_is_pid(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_is_port(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_get_uint(ErlNifEnv*, ERL_NIF_TERM term, unsigned* ip);
ERL_NIF_API int enif_get_long(ErlNifEnv*, ERL_NIF_TERM term, long* ip);
ERL_NIF_API ERL_NIF_TERM enif_make_uint(ErlNifEnv*, unsigned i);
ERL_NIF_API ERL_NIF_TERM enif_make_long(ErlNifEnv*, long i);
ERL_NIF_API ERL_NIF_TERM enif_make_tuple_from_array(ErlNifEnv*, const ERL_NIF_TERM arr[], unsigned cnt);
ERL_NIF_API ERL_NIF_TERM enif_make_list_from_array(ErlNifEnv*, const ERL_NIF_TERM arr[], unsigned cnt);
ERL_NIF_API int enif_is_empty_list(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API ErlNifResourceType* enif_open_resource_type(ErlNifEnv*, const char* module_str, const char* name_str, void (*dtor)(ErlNifEnv*,void *), ErlNifResourceFlags flags, ErlNifResourceFlags* tried);
ERL_NIF_API void * enif_alloc_resource(ErlNifResourceType *type, size_t size);
ERL_NIF_API void enif_release_resource(void* obj);
ERL_NIF_API ERL_NIF_TERM enif_make_resource(ErlNifEnv*, void* obj);
ERL_NIF_API int enif_get_resource(ErlNifEnv*, ERL_NIF_TERM term, ErlNifResourceType* type, void** objp);
ERL_NIF_API size_t enif_sizeof_resource(void* obj);
ERL_NIF_API unsigned char* enif_make_new_binary(ErlNifEnv*,size_t size,ERL_NIF_TERM* termp);
ERL_NIF_API int enif_is_list(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_is_tuple(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_get_atom_length(ErlNifEnv*, ERL_NIF_TERM atom, unsigned* len, ErlNifCharEncoding);
ERL_NIF_API int enif_get_list_length(ErlNifEnv* env, ERL_NIF_TERM term, unsigned* len);
ERL_NIF_API ERL_NIF_TERM enif_make_atom_len(ErlNifEnv* env, const char* name, size_t len);
ERL_NIF_API int enif_make_existing_atom_len(ErlNifEnv* env, const char* name, size_t len, ERL_NIF_TERM* atom, ErlNifCharEncoding);
ERL_NIF_API ERL_NIF_TERM enif_make_string_len(ErlNifEnv* env, const char* string, size_t len, ErlNifCharEncoding);
ERL_NIF_API ErlNifEnv* enif_alloc_env(void);
ERL_NIF_API void enif_free_env(ErlNifEnv* env);
ERL_NIF_API void enif_clear_env(ErlNifEnv* env);
ERL_NIF_API int enif_send(ErlNifEnv* env, const ErlNifPid* to_pid, ErlNifEnv* msg_env, ERL_NIF_TERM msg);
ERL_NIF_API ERL_NIF_TERM enif_make_copy(ErlNifEnv* dst_env, ERL_NIF_TERM src_term);
ERL_NIF_API ErlNifPid* enif_self(ErlNifEnv* caller_env, ErlNifPid* pid);
ERL_NIF_API int enif_get_local_pid(ErlNifEnv* env, ERL_NIF_TERM, ErlNifPid* pid);
ERL_NIF_API void enif_keep_resource(void* obj);
ERL_NIF_API ERL_NIF_TERM enif_make_resource_binary(ErlNifEnv*,void* obj,const void* data, size_t size);
ERL_NIF_API int enif_get_int64(ErlNifEnv*, ERL_NIF_TERM term, ErlNifSInt64* ip);
ERL_NIF_API int enif_get_uint64(ErlNifEnv*, ERL_NIF_TERM term, ErlNifUInt64* ip);
ERL_NIF_API ERL_NIF_TERM enif_make_int64(ErlNifEnv*, ErlNifSInt64);
ERL_NIF_API ERL_NIF_TERM enif_make_uint64(ErlNifEnv*, ErlNifUInt64);
ERL_NIF_API int enif_is_exception(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API int enif_make_reverse_list(ErlNifEnv*, ERL_NIF_TERM term, ERL_NIF_TERM *list);
ERL_NIF_API int enif_is_number(ErlNifEnv*, ERL_NIF_TERM term);
ERL_NIF_API void* enif_dlopen(const char* lib, void (*err_handler)(void*,const char*), void* err_arg);
ERL_NIF_API void* enif_dlsym(void* handle, const char* symbol, void (*err_handler)(void*,const char*), void* err_arg);
ERL_NIF_API int enif_consume_timeslice(ErlNifEnv*, int percent);
ERL_NIF_API int enif_is_map(ErlNifEnv* env, ERL_NIF_TERM term);
ERL_NIF_API int enif_get_map_size(ErlNifEnv* env, ERL_NIF_TERM term, size_t *size);
ERL_NIF_API ERL_NIF_TERM enif_make_new_map(ErlNifEnv* env);
ERL_NIF_API int enif_make_map_put(ErlNifEnv* env, ERL_NIF_TERM map_in, ERL_NIF_TERM key, ERL_NIF_TERM value, ERL_NIF_TERM* map_out);
ERL_NIF_API int enif_get_map_value(ErlNifEnv* env, ERL_NIF_TERM map, ERL_NIF_TERM key, ERL_NIF_TERM* value);
ERL_NIF_API int enif_make_map_update(ErlNifEnv* env, ERL_NIF_TERM map_in, ERL_NIF_TERM key, ERL_NIF_TERM value, ERL_NIF_TERM* map_out);
ERL_NIF_API int enif_make_map_remove(ErlNifEnv* env, ERL_NIF_TERM map_in, ERL_NIF_TERM key, ERL_NIF_TERM* map_out);
ERL_NIF_API int enif_map_iterator_create(ErlNifEnv *env, ERL_NIF_TERM map, ErlNifMapIterator *iter, ErlNifMapIteratorEntry entry);
ERL_NIF_API void enif_map_iterator_destroy(ErlNifEnv *env, ErlNifMapIterator *iter);
ERL_NIF_API int enif_map_iterator_is_head(ErlNifEnv *env, ErlNifMapIterator *iter);
ERL_NIF_API int enif_map_iterator_is_tail(ErlNifEnv *env, ErlNifMapIterator *iter);
ERL_NIF_API int enif_map_iterator_next(ErlNifEnv *env, ErlNifMapIterator *iter);
ERL_NIF_API int enif_map_iterator_prev(ErlNifEnv *env, ErlNifMapIterator *iter);
ERL_NIF_API int enif_map_iterator_get_pair(ErlNifEnv *env, ErlNifMapIterator *iter, ERL_NIF_TERM *key, ERL_NIF_TERM *value);
ERL_NIF_API ERL_NIF_TERM enif_schedule_nif(ErlNifEnv*,const char*,int,ERL_NIF_TERM (*)(ErlNifEnv*,int,const ERL_NIF_TERM[]),int,const ERL_NIF_TERM[]);
ERL_NIF_API int enif_has_pending_exception(ErlNifEnv *env, ERL_NIF_TERM* reason);
ERL_NIF_API ERL_NIF_TERM enif_raise_exception(ErlNifEnv *env, ERL_NIF_TERM reason);
ERL_NIF_API int enif_getenv(const char* key, char* value, size_t* value_size);
ERL_NIF_API ErlNifTime enif_monotonic_time(ErlNifTimeUnit);
ERL_NIF_API ErlNifTime enif_time_offset(ErlNifTimeUnit);
ERL_NIF_API ErlNifTime enif_convert_time_unit(ErlNifTime, ErlNifTimeUnit, ErlNifTimeUnit);
ERL_NIF_API ERL_NIF_TERM enif_now_time(ErlNifEnv *env);
ERL_NIF_API ERL_NIF_TERM enif_cpu_time(ErlNifEnv *env);
ERL_NIF_API ERL_NIF_TERM enif_make_unique_integer(ErlNifEnv *env, ErlNifUniqueInteger properties);
ERL_NIF_API int enif_is_current_process_alive(ErlNifEnv *env);
ERL_NIF_API int enif_is_process_alive(ErlNifEnv *env, ErlNifPid *pid);
ERL_NIF_API int enif_is_port_alive(ErlNifEnv *env, ErlNifPort *port_id);
ERL_NIF_API int enif_get_local_port(ErlNifEnv* env, ERL_NIF_TERM, ErlNifPort* port_id);
ERL_NIF_API int enif_term_to_binary(ErlNifEnv *env, ERL_NIF_TERM term, ErlNifBinary *bin);
ERL_NIF_API size_t enif_binary_to_term(ErlNifEnv *env, const unsigned char* data, size_t sz, ERL_NIF_TERM *term, unsigned int opts);
ERL_NIF_API int enif_port_command(ErlNifEnv *env, const ErlNifPort* to_port, ErlNifEnv *msg_env, ERL_NIF_TERM msg);
ERL_NIF_API int enif_thread_type(void);
ERL_NIF_API int enif_snprintf(char * buffer, size_t size, const char *format, ...);
ERL_NIF_API int enif_select(ErlNifEnv* env, ErlNifEvent e, enum ErlNifSelectFlags flags, void* obj, const ErlNifPid* pid, ERL_NIF_TERM ref);
ERL_NIF_API ErlNifResourceType* enif_open_resource_type_x(ErlNifEnv*, const char* name_str, const ErlNifResourceTypeInit*, ErlNifResourceFlags flags, ErlNifResourceFlags* tried);
ERL_NIF_API int enif_monitor_process(ErlNifEnv*,void* obj,const ErlNifPid*,ErlNifMonitor *monitor);
ERL_NIF_API int enif_demonitor_process(ErlNifEnv*,void* obj,const ErlNifMonitor *monitor);
ERL_NIF_API int enif_compare_monitors(const ErlNifMonitor*,const ErlNifMonitor*);
ERL_NIF_API ErlNifUInt64 enif_hash(ErlNifHash type, ERL_NIF_TERM term, ErlNifUInt64 salt);
ERL_NIF_API int enif_whereis_pid(ErlNifEnv *env, ERL_NIF_TERM name, ErlNifPid *pid);
ERL_NIF_API int enif_whereis_port(ErlNifEnv *env, ERL_NIF_TERM name, ErlNifPort *port);
ERL_NIF_API ErlNifIOQueue * enif_ioq_create(ErlNifIOQueueOpts opts);
ERL_NIF_API void enif_ioq_destroy(ErlNifIOQueue *q);
ERL_NIF_API int enif_ioq_enq_binary(ErlNifIOQueue *q, ErlNifBinary *bin, size_t skip);
ERL_NIF_API int enif_ioq_enqv(ErlNifIOQueue *q, ErlNifIOVec *iov, size_t skip);
ERL_NIF_API size_t enif_ioq_size(ErlNifIOQueue *q);
ERL_NIF_API int enif_ioq_deq(ErlNifIOQueue *q, size_t count, size_t *size);
ERL_NIF_API SysIOVec* enif_ioq_peek(ErlNifIOQueue *q, int *iovlen);
ERL_NIF_API int enif_inspect_iovec(ErlNifEnv *env, size_t max_length, ERL_NIF_TERM iovec_term, ERL_NIF_TERM *tail, ErlNifIOVec **iovec);
ERL_NIF_API void enif_free_iovec(ErlNifIOVec *iov);
ERL_NIF_API int enif_ioq_peek_head(ErlNifEnv *env, ErlNifIOQueue *q, size_t *size, ERL_NIF_TERM *head);
ERL_NIF_API char* enif_mutex_name(ErlNifMutex*);
ERL_NIF_API char* enif_cond_name(ErlNifCond*);
ERL_NIF_API char* enif_rwlock_name(ErlNifRWLock*);
ERL_NIF_API char* enif_thread_name(ErlNifTid);
ERL_NIF_API int enif_vfprintf(FILE*, const char *fmt, va_list);
ERL_NIF_API int enif_vsnprintf(char*, size_t, const char *fmt, va_list);
ERL_NIF_API int enif_make_map_from_arrays(ErlNifEnv *env, ERL_NIF_TERM keys[], ERL_NIF_TERM values[], size_t cnt, ERL_NIF_TERM *map_out);
ERL_NIF_API int enif_select_x(ErlNifEnv* env, ErlNifEvent e, enum ErlNifSelectFlags flags, void* obj, const ErlNifPid* pid, ERL_NIF_TERM msg, ErlNifEnv* msg_env);
ERL_NIF_API ERL_NIF_TERM enif_make_monitor_term(ErlNifEnv* env, const ErlNifMonitor*);
ERL_NIF_API void enif_set_pid_undefined(ErlNifPid* pid);
ERL_NIF_API int enif_is_pid_undefined(const ErlNifPid* pid);
ERL_NIF_API ErlNifTermType enif_term_type(ErlNifEnv* env, ERL_NIF_TERM term);
ERL_NIF_API ErlNifResourceType* enif_init_resource_type(ErlNifEnv*, const char* name_str, const ErlNifResourceTypeInit*, ErlNifResourceFlags flags, ErlNifResourceFlags* tried);
ERL_NIF_API int enif_dynamic_resource_call(ErlNifEnv*, ERL_NIF_TERM mod, ERL_NIF_TERM name, ERL_NIF_TERM rsrc, void* call_data);
ERL_NIF_API int enif_get_string_length(ErlNifEnv *env, ERL_NIF_TERM list, unsigned *len, ErlNifCharEncoding encoding);
ERL_NIF_API int enif_make_new_atom(ErlNifEnv *env, const char *name, ERL_NIF_TERM *atom, ErlNifCharEncoding encoding);
ERL_NIF_API int enif_make_new_atom_len(ErlNifEnv *env, const char *name, size_t len, ERL_NIF_TERM *atom, ErlNifCharEncoding encoding);
ERL_NIF_API int enif_set_option(ErlNifEnv *env, ErlNifOption opt, ...);
ERL_NIF_API size_t enif_term_size(ERL_NIF_TERM term);
ERL_NIF_API int enif_get_atom_cache_index(ErlNifEnv *env, ERL_NIF_TERM atom, unsigned *index);
ERL_NIF_API unsigned enif_max_atom_cache_index(void);

/* ---- beamrt extensions ------------------------------------------------ */

/* Registers a statically linked NIF library (its <lib>_nif_init function). */
ERL_NIF_API int beamrt_register_static_nif(ErlNifEntry* (*init)(void));

/* ---- Inline helpers (as in OTP) ---------------------------------------- */

#ifndef ERL_NIF_INLINE
#  define ERL_NIF_INLINE static inline
#endif

#define enif_make_tuple1(ENV,E1) enif_make_tuple(ENV,1,E1)
#define enif_make_tuple2(ENV,E1,E2) enif_make_tuple(ENV,2,E1,E2)
#define enif_make_tuple3(ENV,E1,E2,E3) enif_make_tuple(ENV,3,E1,E2,E3)
#define enif_make_tuple4(ENV,E1,E2,E3,E4) enif_make_tuple(ENV,4,E1,E2,E3,E4)
#define enif_make_tuple5(ENV,E1,E2,E3,E4,E5) enif_make_tuple(ENV,5,E1,E2,E3,E4,E5)
#define enif_make_tuple6(ENV,E1,E2,E3,E4,E5,E6) enif_make_tuple(ENV,6,E1,E2,E3,E4,E5,E6)
#define enif_make_tuple7(ENV,E1,E2,E3,E4,E5,E6,E7) enif_make_tuple(ENV,7,E1,E2,E3,E4,E5,E6,E7)
#define enif_make_tuple8(ENV,E1,E2,E3,E4,E5,E6,E7,E8) enif_make_tuple(ENV,8,E1,E2,E3,E4,E5,E6,E7,E8)
#define enif_make_tuple9(ENV,E1,E2,E3,E4,E5,E6,E7,E8,E9) enif_make_tuple(ENV,9,E1,E2,E3,E4,E5,E6,E7,E8,E9)
#define enif_make_list1(ENV,E1) enif_make_list(ENV,1,E1)
#define enif_make_list2(ENV,E1,E2) enif_make_list(ENV,2,E1,E2)
#define enif_make_list3(ENV,E1,E2,E3) enif_make_list(ENV,3,E1,E2,E3)
#define enif_make_list4(ENV,E1,E2,E3,E4) enif_make_list(ENV,4,E1,E2,E3,E4)
#define enif_make_list5(ENV,E1,E2,E3,E4,E5) enif_make_list(ENV,5,E1,E2,E3,E4,E5)
#define enif_make_list6(ENV,E1,E2,E3,E4,E5,E6) enif_make_list(ENV,6,E1,E2,E3,E4,E5,E6)
#define enif_make_list7(ENV,E1,E2,E3,E4,E5,E6,E7) enif_make_list(ENV,7,E1,E2,E3,E4,E5,E6,E7)
#define enif_make_list8(ENV,E1,E2,E3,E4,E5,E6,E7,E8) enif_make_list(ENV,8,E1,E2,E3,E4,E5,E6,E7,E8)
#define enif_make_list9(ENV,E1,E2,E3,E4,E5,E6,E7,E8,E9) enif_make_list(ENV,9,E1,E2,E3,E4,E5,E6,E7,E8,E9)

#define enif_make_pid(ENV, PID) ((void)(ENV),(const ERL_NIF_TERM)((PID)->pid))
#define enif_compare_pids(A, B) (enif_compare((A)->pid,(B)->pid))
#define enif_select_read(ENV, E, OBJ, PID, MSG, MSG_ENV) \
    enif_select_x(ENV, E, ERL_NIF_SELECT_READ | ERL_NIF_SELECT_CUSTOM_MSG, OBJ, PID, MSG, MSG_ENV)
#define enif_select_write(ENV, E, OBJ, PID, MSG, MSG_ENV) \
    enif_select_x(ENV, E, ERL_NIF_SELECT_WRITE | ERL_NIF_SELECT_CUSTOM_MSG, OBJ, PID, MSG, MSG_ENV)
#define enif_select_error(ENV, E, OBJ, PID, MSG, MSG_ENV) \
    enif_select_x(ENV, E, ERL_NIF_SELECT_ERROR | ERL_NIF_SELECT_CUSTOM_MSG, OBJ, PID, MSG, MSG_ENV)

/* LP64: the 64-bit variants are the long variants (as in OTP). */
#if SIZEOF_LONG == 8
#define enif_get_int64 enif_get_long
#define enif_get_uint64 enif_get_ulong
#define enif_make_int64 enif_make_long
#define enif_make_uint64 enif_make_ulong
#endif

/* ---- Entry point -------------------------------------------------------- */

#ifdef STATIC_ERLANG_NIF_LIBNAME
#  define STATIC_ERLANG_NIF
#endif

#ifdef STATIC_ERLANG_NIF
#  ifdef STATIC_ERLANG_NIF_LIBNAME
#    define ERL_NIF_INIT_NAME(MODNAME) ERL_NIF_INIT_NAME2(STATIC_ERLANG_NIF_LIBNAME)
#    define ERL_NIF_INIT_NAME2(LIB) ERL_NIF_INIT_NAME3(LIB)
#    define ERL_NIF_INIT_NAME3(LIB) LIB ## _nif_init
#  else
#    define ERL_NIF_INIT_NAME(MODNAME) MODNAME ## _nif_init
#  endif
#  define ERL_NIF_INIT_DECL(MODNAME) ErlNifEntry* ERL_NIF_INIT_NAME(MODNAME)(void)
#else
#  define ERL_NIF_INIT_DECL(MODNAME) \
     __attribute__((visibility("default"))) ErlNifEntry* nif_init(void)
#endif

#ifdef __cplusplus
}
#  define ERL_NIF_INIT_PROLOGUE extern "C" {
#  define ERL_NIF_INIT_EPILOGUE }
#else
#  define ERL_NIF_INIT_PROLOGUE
#  define ERL_NIF_INIT_EPILOGUE
#endif

#define ERL_NIF_INIT(NAME, FUNCS, LOAD, RELOAD, UPGRADE, UNLOAD) \
ERL_NIF_INIT_PROLOGUE                                           \
ERL_NIF_INIT_DECL(NAME);                                        \
ERL_NIF_INIT_DECL(NAME)                                         \
{                                                               \
    static ErlNifEntry entry = {                                \
        ERL_NIF_MAJOR_VERSION,                                  \
        ERL_NIF_MINOR_VERSION,                                  \
        #NAME,                                                  \
        sizeof(FUNCS) / sizeof(*FUNCS),                         \
        FUNCS,                                                  \
        LOAD, RELOAD, UPGRADE, UNLOAD,                          \
        ERL_NIF_VM_VARIANT,                                     \
        1,                                                      \
        sizeof(ErlNifResourceTypeInit),                         \
        ERL_NIF_MIN_ERTS_VERSION                                \
    };                                                          \
    return &entry;                                              \
}                                                               \
ERL_NIF_INIT_EPILOGUE

#endif /* __ERL_NIF_H__ */
