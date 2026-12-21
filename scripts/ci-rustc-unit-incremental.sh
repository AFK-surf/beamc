#!/usr/bin/env bash
# RUSTC_WRAPPER for CI. Cargo reads the fingerprint even when a fresh unit
# never invokes rustc. Keep its incremental state beside that fingerprint.
# The command may start with clippy-driver followed by rustc.
set -eu
args=("$@")
out=
index=
prefix=
for ((i = 1; i < ${#args[@]}; i++)); do
    case ${args[i]} in
        --out-dir) out=${args[i+1]-} ;;
        --out-dir=*) out=${args[i]#--out-dir=} ;;
        -Cincremental=?*) index=$i; prefix=-C ;;
        incremental=?*)
            if [[ ${args[i-1]} == -C ]]; then
                index=$i
                prefix=
            fi ;;
    esac
done

if [[ -n $index && $out =~ /build/[^/]+/[^/]+/out$ ]]; then
    # Cargo creates the unit directory for --out-dir. rustc creates incremental/.
    args[index]="${prefix}incremental=${out%/out}/incremental"
    exec "${args[@]}"
fi
exec "$@"
