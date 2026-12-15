# usage: bash build-err.sh <modules...> ; module build, writes errs.log (errors only)
bash build-mod.sh "$@" > bm.out 2>&1; rc=$?
grep -v '^trace\|^✔\|^⣿\|^warning\|linter\|^Note:\|^Hint\|̵' build.log > errs.log
echo "rc $rc"; grep -c "^error" errs.log; grep "^error: Beamc" errs.log | cut -c1-140 | head -40
exit 0
