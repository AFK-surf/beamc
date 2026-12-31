//! Decode a `beamc_stackmap_table` blob (raw bytes from an executable) with the extracted
//! `objtab::decode_stack_maps`, trying the descriptor modes; print JSON rows. Measurement only.
//! usage: sm-dump <table.bin>
use beamc_core::encode::verify::objtab::decode_stack_maps;
fn main() {
    let p = std::env::args().nth(1).expect("table.bin");
    let t = std::fs::read(&p).expect("read");
    let count = u32::from_le_bytes([t[0], t[1], t[2], t[3]]) as usize;
    for (packed, compact) in [(true, true), (true, false), (false, true), (false, false)] {
        if let Some(rows) = decode_stack_maps(&t, packed, compact) {
            let sorted = rows.windows(2).all(|w| w[0].pc < w[1].pc);
            if rows.len() == count && sorted {
                print!("{{\"packed\": {packed}, \"compact\": {compact}, \"rows\": [");
                for (i, r) in rows.iter().enumerate() {
                    if i > 0 {
                        print!(",");
                    }
                    let roots: Vec<String> = r
                        .roots
                        .iter()
                        .map(|(l, k, s)| format!("[{l},{k},{s}]"))
                        .collect();
                    print!("[{},{},[{}]]", r.pc, r.frame_size, roots.join(","));
                }
                println!("]}}");
                return;
            }
        }
    }
    eprintln!("sm-dump: no descriptor mode decodes {count} sorted rows");
    std::process::exit(1);
}
