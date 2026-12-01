//! Erlang distribution cookie digest.

pub use beamc_core::md5::{md5, Context};

/// `dist_util:gen_digest/2`.
pub fn gen_digest(challenge: u32, cookie: &str) -> [u8; 16] {
    let mut s = cookie.as_bytes().to_vec();
    s.extend_from_slice(challenge.to_string().as_bytes());
    md5(&s)
}

#[cfg(test)]
mod tests {
    #[test]
    fn rfc1321_vectors() {
        let hex = |d: [u8; 16]| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(hex(super::md5(b"")), "d41d8cd98f00b204e9800998ecf8427e");
        assert_eq!(hex(super::md5(b"abc")), "900150983cd24fb0d6963f7d28e17f72");
        assert_eq!(
            hex(super::md5(
                b"12345678901234567890123456789012345678901234567890123456789012345678901234567890"
            )),
            "57edf4a22be3c955ac49da2e2107b67a"
        );
    }
}
