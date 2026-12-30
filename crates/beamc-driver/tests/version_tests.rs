use std::process::Command;

#[test]
fn version_flag_prints_embedded_version() {
    let expected = format!("beamc {}\n", env!("BEAMC_VERSION"));
    for flag in ["--version", "-V"] {
        let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
            .arg(flag)
            .output()
            .expect("failed to execute beamc");
        assert!(
            out.status.success(),
            "beamc {flag} failed: status={:?}, stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "unexpected stdout for beamc {flag}"
        );
        assert!(
            out.stderr.is_empty(),
            "unexpected stderr for beamc {flag}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
