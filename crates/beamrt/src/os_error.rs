//! Shared POSIX failure reasons used by Erlang's file and port interfaces.

pub(crate) fn atom_name(error: &std::io::Error) -> &'static str {
    #[cfg(not(target_arch = "wasm32"))]
    use libc::*;
    #[cfg(target_arch = "wasm32")]
    use crate::sys::errno::*;
    match error.raw_os_error() {
        Some(EACCES) => "eacces",
        #[cfg(target_arch = "wasm32")]
        Some(ENOTCAPABLE) => "eacces",
        Some(EAGAIN) => "eagain",
        Some(EBADF) => "ebadf",
        Some(EBUSY) => "ebusy",
        Some(EDQUOT) => "edquot",
        Some(EEXIST) => "eexist",
        Some(EFAULT) => "efault",
        Some(EFBIG) => "efbig",
        Some(EINTR) => "eintr",
        Some(EINVAL) => "einval",
        Some(EISDIR) => "eisdir",
        Some(ELOOP) => "eloop",
        Some(EMFILE) => "emfile",
        Some(EMLINK) => "emlink",
        Some(ENAMETOOLONG) => "enametoolong",
        Some(ENFILE) => "enfile",
        Some(ENODEV) => "enodev",
        Some(ENOENT) => "enoent",
        Some(ENOMEM) => "enomem",
        Some(ENOSPC) => "enospc",
        Some(ENOSYS) => "enosys",
        Some(ENOTDIR) => "enotdir",
        Some(ENOTEMPTY) => "enotempty",
        Some(ENOTSUP) => "enotsup",
        Some(ENXIO) => "enxio",
        Some(EOVERFLOW) => "eoverflow",
        Some(EPERM) => "eperm",
        Some(EPIPE) => "epipe",
        Some(EROFS) => "erofs",
        Some(ESPIPE) => "espipe",
        Some(ESTALE) => "estale",
        Some(ETXTBSY) => "etxtbsy",
        Some(EXDEV) => "exdev",
        #[cfg(target_arch = "wasm32")]
        _ if error.kind() == std::io::ErrorKind::Unsupported => "enotsup",
        _ => "eio",
    }
}

pub(crate) fn atom(error: &std::io::Error) -> crate::term::Eterm {
    crate::atom::atom(atom_name(error))
}
