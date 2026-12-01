//! RFC 1321 MD5 (Erlang distribution cookie digest: `md5(Cookie ++ integer_to_list(Challenge))`).

const S: [u32; 64] = [
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9,
    14, 20, 5, 9, 14, 20, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10, 15,
    21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
];

fn k(i: usize) -> u32 {
    const K: [u32; 64] = [
        0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613,
        0xfd469501, 0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193,
        0xa679438e, 0x49b40821, 0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d,
        0x02441453, 0xd8a1e681, 0xe7d3fbc8, 0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed,
        0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a, 0xfffa3942, 0x8771f681, 0x6d9d6122,
        0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70, 0x289b7ec6, 0xeaa127fa,
        0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665, 0xf4292244,
        0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
        0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb,
        0xeb86d391,
    ];
    K[i]
}

fn compress_block(state: &mut [u32; 4], block: &[u8; 64]) {
    let mut m = [0u32; 16];
    for (word, bytes) in m.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    let [mut a, mut b, mut c, mut d] = *state;
    for (i, &shift) in S.iter().enumerate() {
        let (f, g) = match i / 16 {
            0 => ((b & c) | (!b & d), i),
            1 => ((d & b) | (!d & c), (5 * i + 1) % 16),
            2 => (b ^ c ^ d, (3 * i + 5) % 16),
            _ => (c ^ (b | !d), (7 * i) % 16),
        };
        let tmp = d;
        d = c;
        c = b;
        b = b.wrapping_add(
            a.wrapping_add(f)
                .wrapping_add(k(i))
                .wrapping_add(m[g])
                .rotate_left(shift),
        );
        a = tmp;
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
}

pub(crate) struct Context {
    words: [u32; 4],
    processed: u64,
    buffered: usize,
    tail: [u8; 64],
}

impl Context {
    pub fn new() -> Self {
        Self {
            words: [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476],
            processed: 0,
            buffered: 0,
            tail: [0; 64],
        }
    }

    /// OTP 29 stores 4 state words, 2 length words and a 64-byte buffer in a binary.
    /// The host representation is little-endian on all three beamc targets.
    pub fn encode(&self) -> [u8; 96] {
        let mut bytes = [0; 96];
        for (field, word) in bytes[..16]
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(self.words)
        {
            *field = word.to_le_bytes();
        }
        bytes[16..24].copy_from_slice(&self.processed.to_le_bytes());
        bytes[24..32].copy_from_slice(&(self.buffered as u64).to_le_bytes());
        bytes[32..].copy_from_slice(&self.tail);
        bytes
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let bytes: &[u8; 96] = bytes.try_into().ok()?;
        let mut state = Self::new();
        for (word, field) in state.words.iter_mut().zip(bytes[..16].as_chunks::<4>().0) {
            *word = u32::from_le_bytes(*field);
        }
        state.processed = u64::from_le_bytes(bytes[16..24].try_into().ok()?);
        state.buffered =
            usize::try_from(u64::from_le_bytes(bytes[24..32].try_into().ok()?)).ok()?;
        if state.buffered > 64 {
            return None;
        }
        state.tail.copy_from_slice(&bytes[32..]);
        Some(state)
    }

    pub fn update(&mut self, mut data: &[u8]) {
        if self.buffered != 0 {
            let room = self.tail.len() - self.buffered;
            let copied = room.min(data.len());
            self.tail[self.buffered..self.buffered + copied].copy_from_slice(&data[..copied]);
            if copied == data.len() {
                self.buffered += copied;
                return;
            }
            compress_block(&mut self.words, &self.tail);
            self.processed = self.processed.wrapping_add(64);
            data = &data[copied..];
        }
        let (blocks, tail) = data.as_chunks::<64>();
        for block in blocks {
            compress_block(&mut self.words, block);
        }
        self.processed = self
            .processed
            .wrapping_add((blocks.len() as u64).wrapping_mul(64));
        self.buffered = tail.len();
        self.tail[..tail.len()].copy_from_slice(tail);
    }

    pub fn finish(mut self) -> [u8; 16] {
        if self.buffered == 64 {
            compress_block(&mut self.words, &self.tail);
            self.processed = self.processed.wrapping_add(64);
            self.buffered = 0;
        }
        let length = self
            .processed
            .wrapping_add(self.buffered as u64)
            .wrapping_mul(8);
        let mut padded = [0u8; 128];
        padded[..self.buffered].copy_from_slice(&self.tail[..self.buffered]);
        padded[self.buffered] = 0x80;
        let end = if self.buffered < 56 { 64 } else { 128 };
        padded[end - 8..end].copy_from_slice(&length.to_le_bytes());
        for block in padded[..end].as_chunks::<64>().0 {
            compress_block(&mut self.words, block);
        }
        let mut digest = [0; 16];
        for (field, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(self.words) {
            *field = word.to_le_bytes();
        }
        digest
    }
}

pub fn md5(input: &[u8]) -> [u8; 16] {
    let mut state = Context::new();
    state.update(input);
    state.finish()
}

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
