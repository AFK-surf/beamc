set -u
W0=$(pwd); OTP=$HOME/.cache/shelf/otp-29.1.2/erlang; export PATH=$OTP/bin:$HOME/.cargo/bin:$PATH
B=$W0/target/release/beamc; O=$W0/out2; rm -rf "$O"; mkdir -p "$O/in"
[ -x "$B" ] || { echo "no beamc"; exit 1; }
tar xzf probe.tgz -C "$O/in" && (cd "$O/in" && erlc *.erl) || exit 1
for prog in ${PROGS:-sfcut sfcutf}; do for mode in strict cut; do
  flag=(); [ $mode = cut ] && flag=(--cut-switch)
  d=$O/$mode-$prog; mkdir -p $d
  ( cd $d && MEASURE_KEEP_DIR=$d "$B" --certified "${flag[@]}" --target x86_64-linux --emit exe --runtime $W0/out/libbeamrt.a --entry $prog:main/0 -o $d/$prog.exe "$O/in/$prog.beam" > $d/build.log 2>&1; echo "rc=$?" >> $d/build.log )
  echo "=== $mode-$prog"; tail -3 $d/build.log
  if [ -f $d/$prog.exe ]; then
    objcopy -O binary --only-section=.text $d/$prog.exe $d/text.bin && sha256sum $d/text.bin | cut -d' ' -f1 > $d/text.sha256; rm -f $d/text.bin
    echo "text_sha256 $(cat $d/text.sha256)"; sha256sum $d/program.o | cut -d' ' -f1 > $d/program.o.sha256
    (cd $d && timeout ${RUN_SECS:-60} ./$prog.exe > run.out 2>&1; echo "run rc=$?" >> run.out); tail -2 $d/run.out
    cat $d/link-cmd.txt | head -c 600; echo
  fi
done; done
cp $W0/out/libbeamrt.a $O/ 2>/dev/null; cp $W0/out/provenance.txt $O/ 2>/dev/null
cd $W0 && tar czf probe-out.tgz out2 && ls -la probe-out.tgz
