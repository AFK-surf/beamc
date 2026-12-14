//! An OTP boot (`--entry init:boot/1`) starts in `erl_init:start/2`, which calls the
//! `on_load/0` of zlib, erl_tracer, prim_buffer and prim_file whatever is loaded: the driver
//! refuses the build when any of those modules is missing from the inputs, naming them,
//! instead of linking an executable whose boot ends in `undef`.

use std::path::Path;

#[test]
fn an_otp_boot_without_erl_init_and_its_on_load_modules_is_refused() {
    let f0 = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam");
    let out = std::env::temp_dir().join(format!("beamc-otp-boot-inputs-{}", std::process::id()));
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        // Any existing file passes the runtime lookup, which comes first; nothing is linked.
        .args(["--target", "linux-x86_64", "--runtime"])
        .arg(&f0)
        .args(["--emit", "exe", "--entry", "init:boot/1", "-o"])
        .arg(&out)
        .arg(&f0)
        .output()
        .expect("run beamc");
    assert!(!run.status.success());
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(stderr.contains("needs OTP's erl_init, zlib, erl_tracer, prim_buffer, prim_file among the inputs"), "{stderr}");
    assert!(!out.exists(), "no executable is written");

    // `prim_socket` without `prim_net`: erl_init calls the pair.
    let dir = std::env::temp_dir().join(format!("beamc-otp-boot-inputs-net-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let stub = |name: &str| {
        let path = dir.join(format!("{name}.beam"));
        std::fs::copy(&f0, &path).unwrap();
        path
    };
    let inputs: Vec<_> = ["erl_init", "zlib", "erl_tracer", "prim_buffer", "prim_file", "prim_socket"]
        .iter()
        .map(|m| stub(m))
        .collect();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--target", "linux-x86_64", "--runtime"])
        .arg(&f0)
        .args(["--emit", "exe", "--entry", "init:boot/1", "-o"])
        .arg(&out)
        .args(&inputs)
        .output()
        .expect("run beamc");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(!run.status.success() && stderr.contains("needs OTP's prim_net among the inputs"), "{stderr}");
    let _ = std::fs::remove_dir_all(&dir);
}
