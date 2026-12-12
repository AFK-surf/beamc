#!/bin/bash
# usage: bb.sh <module>  -- build and show errors
bash e-build.sh "$@" > b.log 2>&1; rc=$?
grep -n "^error" ebuild.log | cut -c1-220 | head -30
for l in $(grep -n "^error" ebuild.log | head -4 | cut -d: -f1); do echo "=== $l"; sed -n "${l},$((l+30))p" ebuild.log | grep -v "^  •" | cut -c1-200; done
exit $rc
