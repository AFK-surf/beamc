#!/bin/bash
f=${1:-LiftB0Funs}; n=${2:-16}
L=_remote/build.log
for l in $(grep -n "^error: .*$f.lean" $L | cut -d: -f1); do sed -n "${l},$((l+n))p" $L | cut -c1-200; echo "=="; done | head -${3:-300}
