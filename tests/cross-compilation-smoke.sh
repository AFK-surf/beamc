#!/bin/sh
# Prepare OTP references on a build host, link on any host, and verify on the target.
set -eu

usage() {
    printf '%s\n' \
        "Usage: $0 prepare INPUT" \
        "       $0 build INPUT OUTPUT [beamc target/linker options...]" \
        "       $0 verify INPUT OUTPUT linux|darwin|openbsd [runner [args...]]" >&2
    exit 2
}

[ "$#" -ge 2 ] || usage
action=$1
input=$2
shift 2

compile_nif() {
    sdk=$1
    out=$2
    case "$(uname -s)" in
        Darwin) set -- -bundle -undefined dynamic_lookup ;;
        *) set -- -shared ;;
    esac
    "${CC:-cc}" -fPIC "$@" -I "$sdk" "$sdk/e2e_nif.c" -o "$out/e2e_nif.so"
}

case "$action" in
    prepare)
        [ "$#" -eq 0 ] || usage
        repo=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
        otp_os=$("${ERL:-erl}" +S 2 -noshell -eval '
            "29" = erlang:system_info(otp_release),
            io:put_chars(atom_to_list(element(2, os:type()))),
            halt().')
        mkdir -p "$input"/beams "$input"/nif "$input"/expected
        input=$(CDPATH= cd -- "$input" && pwd)
        fixtures=$repo/crates/beamc-driver/tests
        ERL_FLAGS="+S 2 ${ERL_FLAGS:-}" "${ERLC:-erlc}" -o "$input/beams" \
            "$repo"/tests/fixtures/cross_smoke.erl "$repo"/tests/fixtures/cross_io.erl \
            "$repo"/tests/fixtures/arith.erl "$repo"/tests/fixtures/proc_ring.erl \
            "$fixtures"/e2e_fixtures/e2e_arith.erl "$fixtures"/e2e_fixtures/e2e_nif.erl

        for app in erts kernel stdlib; do
            otp_path=$("${ERL:-erl}" +S 2 -noshell -eval "io:put_chars(code:lib_dir($app, ebin)), halt().")
            case "$app" in
                erts) modules="prim_file prim_buffer prim_socket socket_registry";;
                kernel) modules="socket os";;
                stdlib) modules="lists maps unicode";;
            esac
            for module in $modules; do
                cp "$otp_path/$module.beam" "$input/beams/"
            done
        done
        cp "$repo"/crates/beamrt/include/*.h "$fixtures"/e2e_fixtures/e2e_nif.c "$input/nif/"
        cp "$fixtures"/clbg_fixtures/fannkuchredux.beam "$input/beams/"
        for module in io_lib io_lib_format io_lib_pretty epp io_real; do
            cp "$fixtures/clbg_fixtures/otp29/$module.beam" "$input/beams/"
        done
        cd "$input"
        compile_nif "$input/nif" "$input/nif"
        export ERL_CRASH_DUMP=/dev/null
        "${ERL:-erl}" +S 2 -noshell -pa "$input/beams" \
            -eval "cross_smoke:main([\"$otp_os\"]), halt()." > expected/cross_smoke.out
        "${ERL:-erl}" +S 2 -noshell -pa "$input/beams" \
            -eval 'cross_io:main(), halt().' > expected/cross_io.out
        E2E_NIF_PATH="$input/nif/e2e_nif" "${ERL:-erl}" +S 2 -noshell \
            -pa "$input/beams" -eval 'e2e_nif:main(), halt().' > expected/e2e_nif.out
        cp "$fixtures"/clbg_fixtures/expected/fannkuchredux.out expected/
        rm -f "$input/nif/e2e_nif.so"
        ;;
    build)
        [ "$#" -ge 1 ] || usage
        output=$1
        shift
        mkdir -p "$output"
        beams=$input/beams
        beamc=${BEAMC:-beamc}
        "$beamc" --emit exe --entry cross_smoke:main/1 "$@" -o "$output/cross_smoke" \
            "$beams/cross_smoke.beam" "$beams/e2e_arith.beam" "$beams/arith.beam" \
            "$beams/proc_ring.beam" "$beams/lists.beam" "$beams/os.beam"
        "$beamc" --emit exe --entry cross_io:main "$@" -o "$output/cross_io" \
            "$beams/cross_io.beam" "$beams/prim_file.beam" "$beams/prim_buffer.beam" \
            "$beams/prim_socket.beam" "$beams/socket_registry.beam" "$beams/socket.beam" \
            "$beams/lists.beam" "$beams/maps.beam" "$beams/unicode.beam"
        "$beamc" --emit exe --entry e2e_nif:main "$@" -o "$output/e2e_nif" "$beams/e2e_nif.beam"
        "$beamc" --emit exe --entry fannkuchredux:main/1 "$@" -o "$output/fannkuchredux" \
            "$beams/fannkuchredux.beam" "$beams/lists.beam" "$beams/io_lib.beam" \
            "$beams/io_lib_format.beam" "$beams/io_lib_pretty.beam" "$beams/epp.beam" "$beams/io_real.beam"
        ;;
    verify)
        [ "$#" -ge 2 ] || usage
        input=$(CDPATH= cd -- "$input" && pwd)
        output=$1
        target_os=$2
        shift 2
        cd "$output"
        if [ ! -f e2e_nif.so ]; then
            compile_nif "$input/nif" "$PWD"
        fi
        export BEAMRT_SCHEDULERS=2
        export E2E_NIF_PATH="$PWD/e2e_nif"
        "$@" ./cross_smoke "$target_os" > cross_smoke.out
        "$@" ./cross_io > cross_io.out
        "$@" ./e2e_nif > e2e_nif.out
        "$@" ./fannkuchredux 7 > fannkuchredux.out
        for test in cross_smoke cross_io e2e_nif fannkuchredux; do
            # OTP's erlang:display/1 uses CRLF on some output devices.
            tr -d '\r' < "$input/expected/$test.out" > "$test.expected"
            diff -u "$test.expected" "$test.out"
            printf '%s OK\n' "$test"
        done
        ;;
    *) usage ;;
esac
