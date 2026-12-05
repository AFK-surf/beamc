use beamc_core::Target;
use beamc_driver::{cas::Cas, compile_beams_cas, compile_beams_with_cache, program_cache_key};

#[test]
fn fbip_blocks_library_cache_hits_but_ignores_empty_value() {
    const CHILD: &str = "BEAMC_FBIP_TEST_CHILD";
    let mode = std::env::var(CHILD);
    if let Ok(mode) = mode {
        let path = std::env::temp_dir().join(format!("beamc-fbip-cache-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        let cache = Cas::open(&path).unwrap();
        let target = Target::LinuxX86_64;
        let key = program_cache_key(&[], target, true, b"");
        cache.put_checked(&key, b"existing cached object").unwrap();
        let hit = compile_beams_cas(&[], target, true, &cache, b"");
        let deferred = compile_beams_with_cache(&[], target, true, Some(&cache));
        std::fs::remove_dir_all(path).unwrap();
        if mode == "empty" {
            assert!(hit.unwrap().1.program_hit);
        } else {
            assert!(hit.unwrap_err().contains("BEAMC_FBIP_STATS"));
            assert_eq!(deferred.unwrap_err().stage, "fbip_stats");
        }
        return;
    }
    for (mode, value) in [("empty", ""), ("enabled", "report.json")] {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "fbip_blocks_library_cache_hits_but_ignores_empty_value",
            ])
            .env(CHILD, mode)
            .env("BEAMC_FBIP_STATS", value)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stdout)
        );
    }
}
