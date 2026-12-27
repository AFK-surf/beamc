set -eu
R=$PWD; W=$RUNNER_TEMP/map; mkdir -p $W $RUNNER_TEMP/h88; L=$(erl -noshell -eval 'io:format("~s",[code:lib_dir()]),halt().')
while read -r m; do case "$m" in ''|'#'*) continue;; esac
  if [ $m = hello ]; then (cd $RUNNER_TEMP/h88 && erlc $R/scripts/headline/programs/hello.erl); else cp $L/*/ebin/$m.beam $RUNNER_TEMP/h88/; fi
done < scripts/headline/hello88.txt
export CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build -q --release -p beamc-bench --bin v1b-why 2>&1 | tail -40
time target/release/v1b-why 4 $W/why.tsv $RUNNER_TEMP/h88/*.beam
cut -f5 $W/why.tsv | sort | uniq -c | sort -rn
