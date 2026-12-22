#!/usr/bin/env bash
# bench/gate/stock-olean.sh OUT: the CI's cases of stock .olean reuse (shard-checks.sh runs it), each a `leap build`
# from a fresh HOME over Lake's own build of the project, leap's cache out of reach; OUT/results.jsonl gets a row per
# case, {case, pass, detail}, which verdict.py checks (every case present and passing).
#   convert     bench/gate/stock-olean/tiny: every module converted, stock's messages replayed; a rebuild does nothing
#   edit        then an edit of Tiny/B.lean: it builds from source, the rest from the cache, without Lake's check
#   no-olean    then `--no-olean`: every module built by leap, none of the cache's conversions taken
#   mix-undefined  a call no import defines, one of a declaration with no compiled code (LEAP_TEST_IR_USE), ones of
#                  functions stock's build of the import has no compiled code of (LEAP_TEST_STOCK_IR_DROP), and ones
#                  over a damaged stock .olean of the import: refused
#   mix-again   a second build of the mix project: nothing built or converted again
#   dep-set     the mixing rule over a dependency package leap built (bench/gate/stock-olean/dep): calls of its
#               declaration and its _redArg form convert, and run
#   mix-*       the mixing rule (bench/gate/stock-olean/mix): over a Mix.A and a module Mix.ModA leap built, modules
#               that use their declarations, their boxed and reduced-arity (_redArg) forms, in calls and closures (from a
#               module importing a module too), an auxiliary theorem, and auxiliary definitions that are stock's
#               (mentioned, its own or a module's leap built over a conversion, or called: one of a hygienic name)
#               and a matching compiler specialisation convert and run. Modules that mention an auxiliary definition
#               stock's build has another of (LEAP_TEST_STOCK_AUX_OTHER), are refused
#   overwritten one .olean's bytes changed in place: refused for its hash, the module built from source
#   truncated   one .olean cut short: the same
#   foreign     one .olean's header naming another Lean build, the hashes its build recorded updated to its bytes:
#               refused for the header, the module built from source
#   fault-P     the conversion aborted at phase P (read, decode, records, install; LEAP_TEST_OLEAN_FAULT): the build
#               completes, every module from source, the abort the reason given
#   mathlib     the closure of Mathlib.Logic.Equiv.Array and Mathlib.Computability.TuringMachine.ToPartrec (whose
#               `compile_inductive%` definitions name its inductive types in their `all`) in the shared Mathlib
#               checkout's own build (`lake exe cache get`): over a toolchain set of this revision's Lean core every module
#               converted, over one of an earlier core every module converted or refused with a reason, at least 870
set -uo pipefail
export LEAP_VERIFY_DEP_MEMO_KEY=1
out=$(realpath -m "$1")
repo=$(pwd)
source "$repo/bench/lean-version.sh"
S=${SCRATCH:-$HOME/code/leap-scratch}
BIN=$repo/leap/target/release/leap-elab
TC=$HOME/.elan/toolchains/$LEAN_ELAN/bin
set=$S/deps/leap/$(python3 -B bench/leapmeta-key.py dir HEAD)
w=/tmp/gate-stock-olean
rm -rf "$out" "$w"; mkdir -p "$out" "$w"
trap 'rm -rf "$w"' EXIT
results=$out/results.jsonl
row() { python3 -c 'import json, sys; print(json.dumps({"case": sys.argv[1], "pass": sys.argv[2] == "1", "detail": sys.argv[3]}))' "$@" >> "$results"; }
# A `leap build` in DIR with the HOME of HOME_NAME (by default NAME, a fresh one), its output in OUT/NAME.log; the leap
# cache out of reach.
build() {
  local name=$1 dir=$2 home=$w/home-${HOME_NAME:-$1}; shift 2
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  (cd "$dir" && HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build "$@") > "$out/$name.log" 2>&1
}
# The rows of the build in DIR converted from stock's .olean files, and all its rows.
converted() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"olean":true'; }
rows() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module"'; }
refused() { grep -h "$2: its stock .olean is not used" "$out/$1.log" "$w/$1"/.lake/leap/*.log 2>/dev/null | head -1; }
cp -r bench/gate/stock-olean/tiny "$w/base"
(cd "$w/base" && "$TC/lake" build) > "$out/lake.log" 2>&1 || { row lake 0 "lake build of the tiny project failed"; exit 1; }
A=.lake/build/lib/lean/Tiny/A

cp -r "$w/base" "$w/convert"
build convert "$w/convert"; code=$?
n=$(converted "$w/convert")
s=$(date +%s%N); HOME_NAME=convert build convert-again "$w/convert"; again=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
# Fully cached rebuild over stock conversions preserves `olean` and `onStandIns` provenance.
python3 - "$w/convert/.lake/leap/build/status.jsonl" <<'PY'
import json, sys
rows = {r["module"]: r for r in map(json.loads, open(sys.argv[1]))}
assert rows["Tiny.A"].get("cached") is True and rows["Tiny.A"].get("olean") is True and rows["Tiny.A"].get("onStandIns") is False, rows["Tiny.A"]
assert rows["Tiny.B"].get("cached") is True and rows["Tiny.B"].get("olean") is True and rows["Tiny.B"].get("onStandIns") is True, rows["Tiny.B"]
assert rows["Tiny"].get("cached") is True and rows["Tiny"].get("olean") is True and rows["Tiny"].get("onStandIns") is True, rows["Tiny"]
PY
conv_prov=$?
# Lake's log of the stock build is replayed: Tiny.B's `#eval`.
grep -q "info: Tiny/B.lean:.*55" "$out/convert.log"; replayed=$?
[ $code = 0 ] && [ "$n" = 3 ] && [ $replayed = 0 ] && [ $again = 0 ] && [ $conv_prov = 0 ] && ! grep -q "Built Tiny" "$out/convert-again.log"
row convert $(( $? == 0 )) "exit $code, $n of 3 converted, messages $([ $replayed = 0 ] && echo replayed || echo missing); rebuild exit $again prov $conv_prov in $ms ms"
# `--no-olean` over the conversions the cache kept (against a snapshot of `home-convert` before `edit`):
# every module built by leap, none taken from the cache.
cp -a "$w/home-convert" "$w/home-no-olean"
HOME_NAME=no-olean build no-olean "$w/convert" --no-olean; code=$?
n=$(converted "$w/convert"); cached=$(cat "$w/convert"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"cached":true')
[ $code = 0 ] && [ "$n" = 0 ] && [ "$cached" = 0 ] && [ "$(rows "$w/convert")" -ge 3 ]
row no-olean $(( $? == 0 )) "exit $code, $n converted, $cached from the cache"
rm -rf "$w/home-no-olean"
# An edit over the conversions the cache kept (same checkout): the edited module builds from source, the others come
# from the cache, and Lake's check of the stock .olean files does not run (none is both up to date and missing).
echo '-- an edit' >> "$w/convert/Tiny/B.lean"
s=$(date +%s%N); HOME_NAME=convert build edit "$w/convert"; code=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
b=$(grep -h '"module":"Tiny.B"' "$w/convert"/.lake/leap/*/status.jsonl)
cp "$w/convert/.lake/leap/build/status.jsonl" "$w/convert/edit-status.jsonl"
# Fully cached rebuild with no edits preserves identical artifacts, `olean` on Tiny.A, and `onStandIns` on Tiny.B/Tiny.
HOME_NAME=convert build edit-again "$w/convert"; edit_again=$?
cp "$w/convert/.lake/leap/build/status.jsonl" "$w/convert/edit-again-status.jsonl"
# Partial rebuild editing only Tiny.lean leaves both Tiny.A (olean) and Tiny.B (source-built importer) cached in Zygote.
echo '-- root edit' >> "$w/convert/Tiny.lean"
HOME_NAME=convert build edit-root "$w/convert"; edit_root=$?
python3 - "$w/convert/edit-status.jsonl" "$w/convert/edit-again-status.jsonl" "$w/convert/.lake/leap/build/status.jsonl" <<'PY'
import json, sys
r1 = {r["module"]: r for r in map(json.loads, open(sys.argv[1]))}
r2 = {r["module"]: r for r in map(json.loads, open(sys.argv[2]))}
r3 = {r["module"]: r for r in map(json.loads, open(sys.argv[3]))}
for m in ("Tiny.A", "Tiny.B", "Tiny"):
    assert r1[m]["artifact"] == r2[m]["artifact"], (m, r1[m], r2[m])
    assert bool(r1[m].get("olean")) == bool(r2[m].get("olean")), (m, r1[m], r2[m])
    assert r1[m].get("onStandIns") == r2[m].get("onStandIns"), (m, r1[m], r2[m])
assert r2["Tiny.A"].get("cached") is True and r2["Tiny.A"].get("olean") is True and r2["Tiny.A"].get("onStandIns") is False, r2["Tiny.A"]
assert r2["Tiny.B"].get("cached") is True and "olean" not in r2["Tiny.B"] and r2["Tiny.B"].get("onStandIns") is True, r2["Tiny.B"]
assert r2["Tiny"].get("cached") is True and "olean" not in r2["Tiny"] and r2["Tiny"].get("onStandIns") is True, r2["Tiny"]
assert r3["Tiny.A"].get("cached") is True and r3["Tiny.A"].get("olean") is True and r3["Tiny.A"].get("onStandIns") is False, r3["Tiny.A"]
assert r3["Tiny.B"].get("cached") is True and "olean" not in r3["Tiny.B"] and r3["Tiny.B"].get("onStandIns") is True, r3["Tiny.B"]
assert "olean" not in r3["Tiny"] and r3["Tiny"].get("onStandIns") is True, r3["Tiny"]
PY
edit_prov=$?
[ $code = 0 ] && [ $edit_again = 0 ] && [ $edit_root = 0 ] && [ $edit_prov = 0 ] && ! grep -q "Converting" "$out/edit.log" && [[ $b == *'"status":"built"'* && $b != *'"olean":true'* ]]
row edit $(( $? == 0 )) "exit $code/$edit_again/$edit_root prov $edit_prov in $ms ms; $(grep -c Converting "$out/edit.log") Converting lines; Tiny.B: ${b:0:80}"
rm -rf "$w/convert" "$w/home-convert"

# The mixing rule, over an import leap built: bench/gate/stock-olean/mix's Mix.A built by leap alone, then the rest
# converted over it with the same cache. Mix.Run is edited, so that leap builds it and runs Mix.Pos's converted code.
cp -r bench/gate/stock-olean/mix "$w/mix-base"
(cd "$w/mix-base" && "$TC/lake" build) > "$out/mix-lake.log" 2>&1 || { row mix 0 "lake build of the mix project failed"; exit 1; }
cp -r "$w/mix-base" "$w/mix"
echo '-- an edit' >> "$w/mix/Mix/Run.lean"
HOME_NAME=mix build mix-a "$w/mix" --no-olean Mix.A Mix.ModA; a=$?
build mix "$w/mix"; code=$?
mrow() { grep -h "\"module\":\"$1\"" "$w/mix"/.lake/leap/build/status.jsonl; }
taken() { [[ $(mrow "$1") == *'"olean":true'* ]]; }
refused_for() { [[ $(refused mix "$1") == *"$2"* ]]; }
state() { taken "$1" && echo converted || echo "built: $(refused mix "$1" | sed 's/.*not used: //' | cut -c1-120)"; }
# What Mix.Pos's compiled code calls, in stock's build: A's declaration `scale` and the boxed form `bump._boxed`.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Pos useScale bumpFns 2>&1)
[ $a = 0 ] && [ $code = 0 ] && ! taken Mix.A && taken Mix.Pos && taken Mix.Thm \
  && [[ $uses == *"useScale: #[scale"* && $uses == *"bumpFns: #[bump._boxed]"* ]]
row mix-taken $(( $? == 0 )) "exit $a, $code; Mix.A $(taken Mix.A && echo converted || echo leap-built); Mix.Pos $(state Mix.Pos), calling ${uses//$'\n'/; }; Mix.Thm $(state Mix.Thm)"
grep -q '27, \[2, 3\], 5, \[8, 7\], 4, "a", "b", 1, \[2\]' "$out/mix.log" && grep -q "info: Mix/Run.lean:.*report 3" "$out/mix.log" && grep -q "info: Mix/Run.lean:.*\[11, 21\]" "$out/mix.log" && ! taken Mix.Run
row mix-run $(( $? == 0 )) "Mix.Run $(state Mix.Run); $(grep -h 'info: Mix/Run' "$out/mix.log" | tr '\n' ';')"
# Mix.Red calls the reduced-arity forms of lenA and pick in full (pick's drops parameters between kept ones and takes a
# scalar): taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Red useLen usePick 2>&1)
taken Mix.Red && [[ $uses == *"useLen: #[lenA._redArg,"* && $uses == *"usePick: #[pick._redArg]"* ]]
row mix-redarg $(( $? == 0 )) "Mix.Red $(state Mix.Red), calling ${uses//$'\n'/; }"
# Mix.Io calls a function in IO and emptyA's reduced-arity form of a single void parameter, passing ◾ for each: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Io useReport emptyCount 2>&1)
taken Mix.Io && [[ $uses == *"useReport: #[Nat.add, report]"* && $uses == *"emptyA._redArg]"* ]]
row mix-io $(( $? == 0 )) "Mix.Io $(state Mix.Io), calling ${uses//$'\n'/; }"
# Mix.ModB, a module importing the module Mix.ModA at the exported level (whose IR its view holds as bodiless externs),
# calls boxMap._redArg, whose kept parameters leap's own IR of Mix.ModA shows: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.ModB useBox 2>&1)
taken Mix.ModB && [[ $uses == *"useBox: #[boxMap._redArg"* ]]
row mix-module $(( $? == 0 )) "Mix.ModB $(state Mix.ModB), calling ${uses//$'\n'/; }"
# Mix.Lens's closure of lenA is a partial application of its reduced-arity form's boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Lens lenFns 2>&1)
taken Mix.Lens && [[ $uses == *"lenFns: #[lenA._redArg._boxed]"* ]]
row mix-closure $(( $? == 0 )) "Mix.Lens $(state Mix.Lens), calling ${uses//$'\n'/; }"
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Spec mapSome 2>&1)
inner=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.A outerMap._at_.nestedWrap.spec_0 2>&1)
inlined=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Run importedMap 2>&1)
taken Mix.Spec && ! taken Mix.Run && [[ $uses == *"outerMap._at_.nestedWrap.spec_0"* && $inner == *"List.mapM.loop._at_.wrapAll.spec_0"* && $inlined == *"outerMap._at_.nestedWrap.spec_0"* ]] && grep -Fq 'some [3, 5]' "$out/mix.log"
spec=$?; spec_detail="Mix.Spec $(state Mix.Spec), calling $uses; $inner; $inlined"
taken Mix.Q && taken Mix.R
row mix-chain $(( $? == 0 )) "Mix.Q $(state Mix.Q); Mix.R $(state Mix.R)"
# Mix.Hyg calls the reduced-arity form of Mix.A's definition of a hygienic name, which is stock's, and holds a closure
# of its boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Hyg useHyg hygFns 2>&1)
taken Mix.Hyg && [[ $uses == *"useHyg: #[hygLen._redArg._@.Mix.A."*"._hyg."* && $uses == *"hygFns: #[hygLen._redArg."*"_@"*".Mix.A."*"._boxed]"* ]] \
  && grep -q 'info: Mix/Run.lean:.*hyg 7 \[4\]' "$out/mix.log"
row mix-hygienic $(( $? == 0 )) "Mix.Hyg $(state Mix.Hyg), calling ${uses//$'\n'/; }; $(grep -h 'info: Mix/Run.lean:.*hyg' "$out/mix.log")"
# Mix.HygExt calls Mix.A's hygienic `@[extern]` hygAdd: equal to stock's, but its compiled code is the attribute's:
# refused.
refused_for Mix.HygExt "an \`@[extern]\` definition"
row mix-hygienic-extern $(( $? == 0 )) "Mix.HygExt $(state Mix.HygExt)"
# Stock's ackA.match_1 read as another definition (LEAP_TEST_STOCK_AUX_OTHER): Mix.Q, which mentions it, is refused;
# Mix.R, which mentions Mix.Q's qf.match_1, is taken over the Mix.Q leap built.
cp -r "$w/mix-base" "$w/mix-other"
MIX_OTHER_BODY=1 HOME_NAME=mix-other build mix-other-a "$w/mix-other" --no-olean Mix.A
LEAP_TEST_STOCK_AUX_OTHER=ackA.match_1 HOME_NAME=mix-other build mix-other "$w/mix-other"
q=$(refused mix-other Mix.Q); r=$(grep -h '"module":"Mix.R"' "$w/mix-other"/.lake/leap/build/status.jsonl)
[[ $q == *"it mentions ackA.match_1, an auxiliary definition of Mix.A, which leap built: stock's is another"* && $r == *'"olean":true'* ]]
row mix-aux-other $(( $? == 0 )) "Mix.Q: ${q#*not used: }; Mix.R: ${r:0:80}"
# The stock caller still names the same specialisation, but Mix.A compiled it with another body.
why=$(refused mix-other Mix.Spec)
[ "$spec" = 0 ] && [[ $why == *"List.mapM.loop._at_.wrapAll.spec_0, which leap's compiler made in Mix.A: different exported Lean.Compiler.LCNF.baseExt entries"* ]]
row mix-specialised $(( $? == 0 )) "$spec_detail; mismatch: ${why#*not used: }"
rm -rf "$w/mix-other" "$w/home-mix-other"

# Calls the fixture cannot write (LEAP_TEST_IR_USE adds one to each converted module's compiled code): of a function no
# import defines, and of Mix.A's theorem scale_zero, which has no compiled code. Mix.Pos is refused for each.
for use in Mix.nowhere scale_zero; do
  cp -r "$w/mix-base" "$w/mix-$use"
  HOME_NAME=mix-$use build "mix-$use-a" "$w/mix-$use" --no-olean Mix.A
  LEAP_TEST_IR_USE=$use HOME_NAME=mix-$use build "mix-$use" "$w/mix-$use"
  grep -h "Mix.Pos: its stock .olean is not used" "$w/mix-$use"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-$use.why"
  rm -rf "$w/mix-$use" "$w/home-mix-$use"
done
# Stock's build of Mix.A without the compiled code of a function (LEAP_TEST_STOCK_IR_DROP): scale, which Mix.Pos calls,
# and lenA, the wrapper of the lenA._redArg Mix.Red calls; and Mix.A's stock .olean damaged after Lake's build, which
# Lake still offers Mix.Pos over and the rule does not read. Each refuses its importer.
cases=("scale Mix.Pos" "lenA Mix.Red" "damaged Mix.Pos")
for i in 0 1 2; do
  read -r drop caller <<< "${cases[$i]}"
  cp -r "$w/mix-base" "$w/mix-head-$i"
  HOME_NAME=mix-head-$i build "mix-head-$i-a" "$w/mix-head-$i" --no-olean Mix.A
  if [ "$drop" = damaged ]; then
    python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/mix-head-$i/.lake/build/lib/lean/Mix/A.olean"
    HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  else
    LEAP_TEST_STOCK_IR_DROP=$drop HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  fi
  grep -h "$caller: its stock .olean is not used" "$w/mix-head-$i"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-head-$i.why"
  rm -rf "$w/mix-head-$i" "$w/home-mix-head-$i"
done
grep -q "calls Mix.nowhere, which none of its imports defines" "$out/mix-Mix.nowhere.why" \
  && grep -q "calls scale_zero, of which leap's build of Mix.A has no compiled code" "$out/mix-scale_zero.why" \
  && grep -q "calls scale, which leap's build of Mix.A compiles to (@& tobj, @& tobj) → tobj, stock's to none" "$out/mix-head-0.why" \
  && grep -q "calls lenA._redArg, whose declaration leap's build of Mix.A compiles to (◾, @& tobj) → tobj via (1), stock's to none" "$out/mix-head-1.why" \
  && grep -q "of Mix.A, whose stock build is not read: .*Mix/A.olean: its hash" "$out/mix-head-2.why"
row mix-undefined $(( $? == 0 )) "$(cat "$out"/mix-Mix.nowhere.why "$out"/mix-scale_zero.why "$out"/mix-head-*.why | sed 's/.*not used: //' | tr '\n' ';')"

# A second build of the mix project, with the same cache: nothing is built or converted again.
HOME_NAME=mix build mix-again "$w/mix"; again=$?
[ $again = 0 ] && ! grep -q "Built Mix\|Converted Mix" "$out/mix-again.log"
row mix-again $(( $? == 0 )) "exit $again; $(grep -c 'Built Mix\|Converted Mix' "$out/mix-again.log") modules built or converted again"

# The mixing rule over an import of the dependency set that leap built: dep/top's modules over dep/base's Base, a path
# dependency, which leap builds alone first. Top.Ok, which calls Base's declaration, and Top.Red, which calls
# lenB._redArg, convert; Top.Run is edited, so that leap builds it and runs their converted code.
cp -r bench/gate/stock-olean/dep "$w/dep-base"
(cd "$w/dep-base/top" && "$TC/lake" build) > "$out/dep-lake.log" 2>&1 || { row dep-set 0 "lake build of the dep project failed"; exit 1; }
cp -r "$w/dep-base" "$w/dep"
echo '-- an edit' >> "$w/dep/top/Top/Run.lean"
HOME_NAME=dep build dep-base "$w/dep/top" --no-olean Base; a=$?
HOME_NAME=dep build dep "$w/dep/top"; code=$?
drow() { cat "$w/dep/top"/.lake/leap/*/status.jsonl 2>/dev/null | grep -h "\"module\":\"$1\""; }
dwhy() { grep -h "$1: its stock .olean is not used" "$w/dep/top"/.lake/leap/*.log 2>/dev/null | head -1; }
uses=$(cd "$w/dep-base/top" && "$TC/lake" env "$TC/lean" --run "$w/mix-base/IrUses.lean" Top.Red useLenB 2>&1)
[ $a = 0 ] && [ $code = 0 ] && [[ $(drow Base) != *'"olean":true'* && $(drow Top.Ok) == *'"olean":true'* && $(drow Top.Red) == *'"olean":true'* ]] \
  && grep -q "info: Top/Run.lean:.*(8, 4)" "$out/dep.log" \
  && [[ $uses == *"useLenB: #[lenB._redArg,"* ]]
row dep-set $(( $? == 0 )) "exit $a, $code; Base $([[ $(drow Base) == *'"olean":true'* ]] && echo converted || echo leap-built); Top.Ok $([[ $(drow Top.Ok) == *'"olean":true'* ]] && echo converted || echo built); Top.Red $([[ $(drow Top.Red) == *'"olean":true'* ]] && echo converted || echo "built: $(dwhy Top.Red | sed 's/.*not used: //' | cut -c1-120)"), calling $uses"

case_refused() {
  local name=$1 want=$2
  build "$name" "$w/$name"; local code=$?
  local why; why=$(refused "$name" Tiny.A)
  [ $code = 0 ] && [[ $why == *"$want"* ]] && grep -q '"module":"Tiny.A","status":"built"' "$w/$name"/.lake/leap/build/status.jsonl
  row "$name" $(( $? == 0 )) "exit $code; ${why:-Tiny.A not refused}"
  rm -rf "$w/$name" "$w/home-$name"
}
cp -r "$w/base" "$w/overwritten"
python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/overwritten/$A.olean"
case_refused overwritten "its build recorded"
cp -r "$w/base" "$w/truncated"
truncate -s 4096 "$w/truncated/$A.olean"
case_refused truncated "its build recorded"
cp -r "$w/base" "$w/foreign"
python3 - "$w/foreign/$A" <<'PY'
import json, sys
M, MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1
def murmur(key, seed=11):
    h = (seed ^ (len(key) * M)) & MASK
    for i in range(len(key) // 8):
        k = (int.from_bytes(key[i * 8:i * 8 + 8], 'little') * M) & MASK
        k ^= k >> 47
        h = ((h ^ ((k * M) & MASK)) * M) & MASK
    tail, rem = key[len(key) // 8 * 8:], len(key) & 7
    for j in range(rem - 1, -1, -1): h ^= tail[j] << (8 * j)
    if rem: h = (h * M) & MASK
    h ^= h >> 47; h = (h * M) & MASK; h ^= h >> 47
    return h
def lake_hash(b):
    k = (murmur(b) * M) & MASK; k ^= k >> 47; k ^= M
    return format(((1723 ^ k) * M) & MASK, '016x')
base = sys.argv[1]
b = bytearray(open(base + '.olean', 'rb').read())
b[40:80] = b'0123456789abcdef0123456789abcdef01234567'
open(base + '.olean', 'wb').write(b)
old, new = open(base + '.olean.hash').read().strip(), lake_hash(bytes(b))
open(base + '.olean.hash', 'w').write(new)
trace = json.load(open(base + '.trace'))
outputs = trace['outputs']
outputs['o'] = [new + '.olean' if o == old + '.olean' else o for o in outputs['o']] if isinstance(outputs['o'], list) else new + '.olean'
json.dump(trace, open(base + '.trace', 'w'))
PY
case_refused foreign "written by the Lean build"

for phase in read decode records install; do
  cp -r "$w/base" "$w/fault-$phase"
  LEAP_TEST_OLEAN_FAULT=$phase build "fault-$phase" "$w/fault-$phase"; code=$?
  n=$(converted "$w/fault-$phase"); all=$(rows "$w/fault-$phase")
  why=$(refused "fault-$phase" Tiny.A)
  [ $code = 0 ] && [ "$n" = 0 ] && [ "$all" -ge 3 ] && [[ $why == *SIGABRT* ]]
  row "fault-$phase" $(( $? == 0 )) "exit $code, $n converted of $all rows; ${why:-no reason given}"
  rm -rf "$w/fault-$phase" "$w/home-fault-$phase"
done

cp -al "$S/ml-check" "$w/mathlib" 2>/dev/null || { rm -rf "$w/mathlib"; cp -r "$S/ml-check" "$w/mathlib"; }
rm -rf "$w/mathlib/.lake/leap"
build mathlib "$w/mathlib" Mathlib.Logic.Equiv.Array Mathlib.Computability.TuringMachine.ToPartrec; code=$?
n=$(converted "$w/mathlib"); all=$(rows "$w/mathlib")
# Over a toolchain set of this revision's Lean core (its core key, leapmeta-key.py core) leap's build names every
# declaration as stock's and every module converts. A set of an earlier core may name toolchain declarations apart
# (its recorded renames): the modules that call them, and those over the modules leap then built, are refused with
# that reason, and at least 870 convert.
grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log > "$out/mathlib-refused.txt" 2>/dev/null
nrefused=$(grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | cut -d: -f1 | sort -u | wc -l)
renamed=$(grep -h "names apart" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | wc -l)
if [ "$(cat "$set/core-key" 2>/dev/null)" = "$(python3 -B bench/leapmeta-key.py core HEAD)" ]; then
  [ $code = 0 ] && [ "$n" = "$all" ]
else
  [ $code = 0 ] && [ "$n" -ge 870 ] && [ $(( n + nrefused )) = "$all" ]
fi
row mathlib $(( $? == 0 )) "exit $code, $n of $all converted, $nrefused refused with a reason ($renamed for names leap's toolchain renames)"
rm -rf "$w/mathlib" "$w/home-mathlib"

# LSP end-to-end on a `lake build`-only workspace: open Tiny/B.lean via `leap serve` and wait for fileProgress.
lsp_open() {
  local name=$1 dir=$2 mode=$3 rel=${4:-Tiny/B.lean} home=$w/home-${HOME_NAME:-$1}
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  env -u LEAP_TOOLCHAIN -u LEAP_LEAN_PATH \
    HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    python3 - "$BIN" "$dir" "$mode" "$rel" > "$out/$name.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time

bin_path, ws_dir, mode, rel = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(), sys.argv[3], sys.argv[4]
b_path = ws_dir / rel
b_uri = b_path.as_uri()
b_text = b_path.read_text()

proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir),
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    bufsize=0,
)

def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()

rx_buf = bytearray()

def recv(deadline):
    while True:
        sep = rx_buf.find(b"\r\n\r\n")
        if sep != -1:
            headers = {}
            for line in rx_buf[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                headers[k.strip().lower()] = v.strip()
            n = int(headers.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx_buf) >= end:
                body = bytes(rx_buf[sep + 4:end])
                del rx_buf[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk:
            return None
        rx_buf.extend(chunk)

send({
    "jsonrpc": "2.0", "id": 1, "method": "initialize",
    "params": {"processId": None, "rootUri": ws_dir.as_uri(), "capabilities": {}},
})
deadline = time.time() + 180
init_ok = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    if msg.get("id") == 1:
        init_ok = "result" in msg
        break
assert init_ok, "initialize failed"
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
open_params = {
    "textDocument": {"uri": b_uri, "languageId": "lean4", "version": 1, "text": b_text},
}
if mode != "default":
    open_params["dependencyBuildMode"] = mode
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": open_params})

diags = None
saw_progress = False
saw_empty_progress = False
saw_dep_build = False
done = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    m = msg.get("method")
    if m == "textDocument/publishDiagnostics" and msg["params"].get("uri") == b_uri:
        diags = msg["params"].get("diagnostics", [])
        for d in diags:
            dm = d.get("message", "")
            if "Loading prebuilt dependencies" in dm or "Building dependencies" in dm:
                saw_dep_build = True
        if saw_empty_progress:
            done = True
            break
    elif m == "$/lean/fileProgress" and msg["params"].get("textDocument", {}).get("uri") == b_uri:
        proc_list = msg["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in proc_list):
            saw_progress = True
            saw_empty_progress = False
        else:
            saw_empty_progress = True
            if saw_progress or diags is not None or any(p.get("kind") == 2 for p in proc_list):
                done = True
                break

send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try:
    proc.wait(timeout=10)
except subprocess.TimeoutExpired:
    proc.kill()
stderr_text = proc.stderr.read().decode("utf-8", "replace")
errs = [d for d in (diags or []) if d.get("severity", 1) == 1]
infos = [d.get("message", "") for d in (diags or []) if d.get("severity") == 3]
panicked = "panicked at" in stderr_text
if not done or panicked:
    sys.stderr.write(stderr_text[-2000:])
print(json.dumps({"done": done, "errors": len(errs), "infos": infos, "panicked": panicked, "firstError": errs[0]["message"] if errs else None, "sawDepBuild": saw_dep_build}))
sys.exit(0 if (done and not panicked) else 1)
PY
}

# lsp-never: fresh `lake build`-only workspace converts Tiny.A from stock .olean without from-source elaboration;
# when Tiny.A.lean is edited (stale .olean), dependencyBuildMode=never refuses to elaborate Tiny.A from source.
cp -r "$w/base" "$w/lsp-never"
lsp_open lsp-never "$w/lsp-never" never; code=$?
n=$(converted "$w/lsp-never")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never.log" 2>/dev/null || echo 99)
rm -rf "$w/lsp-never" "$w/home-lsp-never"
cp -r "$w/base" "$w/lsp-never-stale"
printf '\ndef extraStale : Nat := 7\n' >> "$w/lsp-never-stale/Tiny/A.lean"
lsp_open lsp-never-stale "$w/lsp-never-stale" never; scode=$?
serrs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never-stale.log" 2>/dev/null || echo 0)
stale_built=$(cat "$w/lsp-never-stale"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module":"Tiny.A","status":"built"' || true)
stale_built=${stale_built:-0}
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $scode = 0 ] && [ "$serrs" -ge 1 ] && [ "$stale_built" = 0 ]
row lsp-never $(( $? == 0 )) "exit $code, errors $errs, $n converted; stale exit $scode, errors $serrs, built $stale_built"
rm -rf "$w/lsp-never-stale" "$w/home-lsp-never-stale"

# lsp-always: fresh `lake build`-only workspace converts Tiny.A from stock .olean, and a second open reuses it.
cp -r "$w/base" "$w/lsp-always"
lsp_open lsp-always "$w/lsp-always" always; code=$?
n=$(converted "$w/lsp-always")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-always.log" 2>/dev/null || echo 99)
ino0=$(stat -c '%i' "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
touch "$w/lsp-always/.lake/leap/build/.no-republish-sentinel"
HOME_NAME=lsp-always lsp_open lsp-always-again "$w/lsp-always" always; acode=$?
ino1=$(stat -c '%i' "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
reopen_ok=0
[ -f "$w/lsp-always/.lake/leap/build/.no-republish-sentinel" ] && [ "$ino0" != "0" ] && [ "$ino0" = "$ino1" ] \
  && python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["done"] and not d["panicked"] and d["errors"]==0 and not d["sawDepBuild"]' "$out/lsp-always-again.log" 2>/dev/null \
  && reopen_ok=1
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $acode = 0 ] && [ "$reopen_ok" = 1 ]
row lsp-always $(( $? == 0 )) "exit $code, errors $errs, $n converted; reopen exit $acode, sentinel+inode($ino0==$ino1) ok=$reopen_ok"
rm -rf "$w/lsp-always" "$w/home-lsp-always"

# path-olean: stock .olean conversions isolate unequal-length checkouts and distinct lexical symlinks sharing one
# canonical file (derived-only getFileName.utf8ByteSize, no path bytes), preserve same-checkout warm hits, and keep
# --no-olean + portable source builds independent.
make_path_olean_ws() {
  local d=$1 fresh=$2
  mkdir -p "$d/PathOlean"
  cp "$repo/leap/lean-meta/lean-toolchain" "$d/lean-toolchain"
  cat > "$d/lakefile.toml" <<'TOML'
name = "PathOlean"
defaultTargets = ["PathOlean"]

[[lean_lib]]
name = "PathOlean"
TOML
  cat > "$d/PathOlean.lean" <<'LEAN'
import PathOlean.Pure
import PathOlean.EmbedLen
LEAN
  cat > "$d/PathOlean/Pure.lean" <<'LEAN'
namespace PathOlean
def pureVal : Nat := 7
end PathOlean
LEAN
  cat > "$d/PathOlean/EmbedLen.lean" <<'LEAN'
import Lean
namespace PathOlean
open Lean Elab Term
elab "olean_file_bytes!" : term => return mkNatLit (← getFileName).utf8ByteSize
def fileBytes : Nat := olean_file_bytes!
end PathOlean
LEAN
  if [ "$fresh" = 1 ]; then
    cat > "$d/PathOlean/FreshB.lean" <<'LEAN'
import PathOlean.Pure
import PathOlean.EmbedLen
import Lean
namespace PathOlean
open Lean Elab Command
run_cmd logInfo m!"freshB.fileBytes={fileBytes} pure={pureVal}"
end PathOlean
LEAN
  fi
}
make_path_olean_ws "$w/po-A" 0
make_path_olean_ws "$w/po-checkout-B" 1
make_path_olean_ws "$w/po-clean-B" 1
(cd "$w/po-A" && "$TC/lake" build PathOlean) > "$out/po-lake-A.log" 2>&1; c_lk_a=$?
(cd "$w/po-checkout-B" && "$TC/lake" build PathOlean) > "$out/po-lake-B.log" 2>&1; c_lk_b=$?
(cd "$w/po-clean-B" && "$TC/lake" build PathOlean) > "$out/po-lake-cleanB.log" 2>&1; c_lk_cl=$?
HOME_NAME=po-shared build po-A "$w/po-A" PathOlean; c_po_a=$?
cp "$w/po-A/.lake/leap/build/status.jsonl" "$out/po-A.status.jsonl" 2>/dev/null || true
HOME_NAME=po-shared build po-B "$w/po-checkout-B" PathOlean PathOlean.FreshB; c_po_b=$?
cp "$w/po-checkout-B/.lake/leap/build/status.jsonl" "$out/po-B.status.jsonl" 2>/dev/null || true
rm -rf "$w/po-checkout-B/.lake/leap"
HOME_NAME=po-shared build po-B-warm "$w/po-checkout-B" PathOlean PathOlean.FreshB; c_po_bw=$?
cp "$w/po-checkout-B/.lake/leap/build/status.jsonl" "$out/po-B-warm.status.jsonl" 2>/dev/null || true
rm -rf "$w/po-A/.lake/leap"
HOME_NAME=po-shared build po-A-warm "$w/po-A" PathOlean; c_po_aw=$?
cp "$w/po-A/.lake/leap/build/status.jsonl" "$out/po-A-warm.status.jsonl" 2>/dev/null || true
HOME_NAME=po-clean build po-clean-B "$w/po-clean-B" PathOlean PathOlean.FreshB; c_po_cl=$?
cp "$w/po-clean-B/.lake/leap/build/status.jsonl" "$out/po-clean-B.status.jsonl" 2>/dev/null || true
rm -rf "$w/po-A/.lake/leap" "$w/po-checkout-B/.lake/leap"
HOME_NAME=po-shared build po-A-noolean "$w/po-A" --no-olean PathOlean; c_po_na=$?
cp "$w/po-A/.lake/leap/build/status.jsonl" "$out/po-A-noolean.status.jsonl" 2>/dev/null || true
HOME_NAME=po-shared build po-B-noolean "$w/po-checkout-B" --no-olean PathOlean PathOlean.FreshB; c_po_nb=$?
cp "$w/po-checkout-B/.lake/leap/build/status.jsonl" "$out/po-B-noolean.status.jsonl" 2>/dev/null || true

# Distinct lexical symlinks sharing one canonical file under separate stock builds:
mkdir -p "$w/po-sym-shared"
cat > "$w/po-sym-shared/EmbedLen.lean" <<'LEAN'
import Lean
namespace PathOlean
open Lean Elab Term
elab "olean_file_bytes!" : term => return mkNatLit (← getFileName).utf8ByteSize
def fileBytes : Nat := olean_file_bytes!
end PathOlean
LEAN
make_path_olean_ws "$w/po-sym-1" 0
make_path_olean_ws "$w/po-sym-checkout-2" 1
rm -f "$w/po-sym-1/PathOlean/EmbedLen.lean" "$w/po-sym-checkout-2/PathOlean/EmbedLen.lean"
ln -s "$w/po-sym-shared/EmbedLen.lean" "$w/po-sym-1/PathOlean/EmbedLen.lean"
ln -s "$w/po-sym-shared/EmbedLen.lean" "$w/po-sym-checkout-2/PathOlean/EmbedLen.lean"
(cd "$w/po-sym-1" && "$TC/lake" build PathOlean) > "$out/po-sym-lake-1.log" 2>&1; c_lk_s1=$?
(cd "$w/po-sym-checkout-2" && "$TC/lake" build PathOlean) > "$out/po-sym-lake-2.log" 2>&1; c_lk_s2=$?
HOME_NAME=po-sym build po-sym-1 "$w/po-sym-1" PathOlean; c_sym_1=$?
cp "$w/po-sym-1/.lake/leap/build/status.jsonl" "$out/po-sym-1.status.jsonl" 2>/dev/null || true
HOME_NAME=po-sym build po-sym-2 "$w/po-sym-checkout-2" PathOlean PathOlean.FreshB; c_sym_2=$?
cp "$w/po-sym-checkout-2/.lake/leap/build/status.jsonl" "$out/po-sym-2.status.jsonl" 2>/dev/null || true

# Settled dependency-set memo + editor (`ws_imports_up_to_date`) invalidation when a converted dependency's stock
# `.trace` log changes without touching `.lean` sources:
mkdir -p "$w/po-dep/base" "$w/po-dep/top"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/po-dep/base/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/po-dep/top/lean-toolchain"
cat > "$w/po-dep/base/lakefile.toml" <<'TOML'
name = "Base"
defaultTargets = ["Base"]

[[lean_lib]]
name = "Base"
TOML
cat > "$w/po-dep/base/Base.lean" <<'LEAN'
def baseVal : Nat := 19
#eval "dep-log-v1"
LEAN
cat > "$w/po-dep/top/lakefile.toml" <<'TOML'
name = "Top"
defaultTargets = ["Top"]

[[require]]
name = "Base"
path = "../base"

[[lean_lib]]
name = "Top"
TOML
cat > "$w/po-dep/top/Top.lean" <<'LEAN'
import Base
def topVal : Nat := baseVal + 1
LEAN
(cd "$w/po-dep/top" && "$TC/lake" build Top) > "$out/po-dep-lake.log" 2>&1; c_lk_dep=$?
# Backdate all stock files + sources so the dependency-set memo settles immediately on the warm pass.
find "$w/po-dep" -type f -exec touch -d '10 seconds ago' {} +
HOME_NAME=po-dep build po-dep-1 "$w/po-dep/top" Top; c_dep_1=$?
HOME_NAME=po-dep build po-dep-2 "$w/po-dep/top" Top; c_dep_2=$?
cp "$w/po-dep/top/.lake/leap/dependency-set.json" "$out/po-dep-memo-before.json" 2>/dev/null || true
cp "$w/po-dep/top/.lake/leap/set/modules.txt" "$out/po-dep-set-before.txt" 2>/dev/null || true
# Mutate ONLY Base.trace's log entry (v1 -> v2) without touching Base.lean or Top.lean.
python3 - "$w/po-dep/base/.lake/build/lib/lean/Base.trace" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
txt = p.read_text()
assert "dep-log-v1" in txt, "missing dep-log-v1 in Base.trace"
p.write_text(txt.replace("dep-log-v1", "dep-log-v2"))
PY
# Editor check (`leap serve`, dependencyBuildMode=never): ws_imports_up_to_date MUST miss the settled memo and trigger
# stock reconversion of Base (updating Base's artifact hash or reconverting), rather than reusing the stale memo!
HOME="$w/home-po-dep" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  python3 - "$BIN" "$w/po-dep/top" > "$out/po-dep-lsp.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time
bin_path, ws_dir = sys.argv[1], pathlib.Path(sys.argv[2]).resolve()
top_path = ws_dir / "Top.lean"
proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
)
def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()
rx = bytearray()
def recv(deadline):
    while True:
        sep = rx.find(b"\r\n\r\n")
        if sep != -1:
            hdrs = {}
            for line in rx[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                hdrs[k.strip().lower()] = v.strip()
            n = int(hdrs.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx) >= end:
                body = bytes(rx[sep + 4:end]); del rx[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk: return None
        rx.extend(chunk)
send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": ws_dir.as_uri(), "capabilities": {}}})
deadline = time.time() + 90
while (m := recv(deadline)) is not None:
    if m.get("id") == 1: break
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
    "textDocument": {"uri": top_path.as_uri(), "languageId": "lean4", "version": 1, "text": top_path.read_text()},
    "dependencyBuildMode": "never",
}})
diags = None
saw_loading = False
saw_progress = False
saw_empty_progress = False
done = False
while time.time() < deadline:
    m = recv(deadline)
    if m is None:
        break
    method = m.get("method")
    if method == "textDocument/publishDiagnostics" and m["params"].get("uri") == top_path.as_uri():
        diags = m["params"].get("diagnostics", [])
        if any("Loading prebuilt dependencies" in d.get("message", "") for d in diags):
            saw_loading = True
        if saw_empty_progress:
            done = True
            break
    elif method == "$/lean/fileProgress" and m["params"].get("textDocument", {}).get("uri") == top_path.as_uri():
        proc_list = m["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in proc_list):
            saw_progress = True
            saw_empty_progress = False
        else:
            saw_empty_progress = True
            if saw_progress or any(p.get("kind") == 2 for p in proc_list):
                done = True
                break
send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try: proc.wait(timeout=10)
except subprocess.TimeoutExpired: proc.kill()
print(json.dumps({"done": done, "saw_loading": saw_loading, "diags": diags}))
sys.exit(0 if done else 1)
PY
c_dep_lsp=$?
cp "$w/po-dep/top/.lake/leap/build/Base.messages" "$out/po-dep-lsp-Base.messages" 2>/dev/null || true
# Downstream CLI check: mutating Base.trace log again (v2 -> v3) must miss settled memo and replay v3.
find "$w/po-dep" -type f -exec touch -d '10 seconds ago' {} +
HOME_NAME=po-dep build po-dep-3 "$w/po-dep/top" Top; c_dep_3=$?
python3 - "$w/po-dep/base/.lake/build/lib/lean/Base.trace" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
p.write_text(p.read_text().replace("dep-log-v2", "dep-log-v3"))
PY
HOME_NAME=po-dep build po-dep-4 "$w/po-dep/top" Top; c_dep_4=$?
cp "$w/po-dep/top/.lake/leap/build/status.jsonl" "$out/po-dep-4.deps.status.jsonl" 2>/dev/null || true

po_detail=$(python3 - "$w" "$out" "$c_lk_a" "$c_lk_b" "$c_lk_cl" "$c_lk_s1" "$c_lk_s2" "$c_lk_dep" \
  "$c_po_a" "$c_po_b" "$c_po_bw" "$c_po_aw" "$c_po_cl" "$c_po_na" "$c_po_nb" "$c_sym_1" "$c_sym_2" \
  "$c_dep_1" "$c_dep_2" "$c_dep_lsp" "$c_dep_3" "$c_dep_4" <<'PY'
import json, sys
from pathlib import Path
w, out = Path(sys.argv[1]), Path(sys.argv[2])
codes = [int(x) for x in sys.argv[3:]]
if any(c != 0 for c in codes):
    print(f"FAIL nonzero exit codes {codes}"); sys.exit(1)
def status(name):
    return {r["module"]: r for r in (json.loads(l) for l in (out / f"{name}.status.jsonl").read_text().splitlines() if l.strip())}
sa, sb, sbw, saw, scl = map(status, ("po-A", "po-B", "po-B-warm", "po-A-warm", "po-clean-B"))
sna, snb, ss1, ss2 = map(status, ("po-A-noolean", "po-B-noolean", "po-sym-1", "po-sym-2"))

len_a = len(str(w / "po-A/PathOlean/EmbedLen.lean"))
len_b = len(str(w / "po-checkout-B/PathOlean/EmbedLen.lean"))
len_cl = len(str(w / "po-clean-B/PathOlean/EmbedLen.lean"))
len_s1 = len(str(w / "po-sym-1/PathOlean/EmbedLen.lean"))
len_s2 = len(str(w / "po-sym-checkout-2/PathOlean/EmbedLen.lean"))
assert len_a != len_b and len_s1 != len_s2

# Require exact per-module conversion in A and B (not generic 'Converting' text), fresh source FreshB, and exact warm hits.
assert sa["PathOlean.EmbedLen"].get("olean") is True and not sa["PathOlean.EmbedLen"].get("cached"), f"A did not convert EmbedLen: {sa['PathOlean.EmbedLen']}"
assert sb["PathOlean.EmbedLen"].get("olean") is True and not sb["PathOlean.EmbedLen"].get("cached"), f"B did not convert EmbedLen: {sb['PathOlean.EmbedLen']}"
assert sb["PathOlean.EmbedLen"]["artifact"] != sa["PathOlean.EmbedLen"]["artifact"], "B EmbedLen artifact matched A"
assert sb["PathOlean.FreshB"].get("status") == "built" and not sb["PathOlean.FreshB"].get("cached") and not sb["PathOlean.FreshB"].get("olean"), f"FreshB not fresh source build: {sb['PathOlean.FreshB']}"
assert sbw["PathOlean.EmbedLen"].get("cached") is True and sbw["PathOlean.EmbedLen"]["artifact"] == sb["PathOlean.EmbedLen"]["artifact"], f"B warm did not hit: {sbw['PathOlean.EmbedLen']}"
assert saw["PathOlean.EmbedLen"].get("cached") is True and saw["PathOlean.EmbedLen"]["artifact"] == sa["PathOlean.EmbedLen"]["artifact"], f"A warm thrashed: {saw['PathOlean.EmbedLen']}"
assert f"freshB.fileBytes={len_b} pure=7" in (out / "po-B.log").read_text(), "po-B leaked A's olean length"
assert f"freshB.fileBytes={len_b} pure=7" in (out / "po-B-warm.log").read_text(), "po-B-warm wrong length"
assert f"freshB.fileBytes={len_cl} pure=7" in (out / "po-clean-B.log").read_text(), "po-clean-B wrong length"
assert f"freshB.fileBytes={len_b} pure=7" in (out / "po-B-noolean.log").read_text(), "po-B-noolean wrong length"

# --no-olean independence + portable source builds preserved:
assert not sna["PathOlean.Pure"].get("cached") and not sna["PathOlean.Pure"].get("olean")
assert not sna["PathOlean.EmbedLen"].get("cached") and not sna["PathOlean.EmbedLen"].get("olean")
assert snb["PathOlean.Pure"].get("cached") is True and not snb["PathOlean.Pure"].get("olean"), "Pure --no-olean must portably hit"
assert not snb["PathOlean.EmbedLen"].get("cached") and not snb["PathOlean.EmbedLen"].get("olean"), "EmbedLen --no-olean must build from source in B"

# Distinct lexical symlinks sharing one canonical file: actual conversion in both, fresh source FreshB, exact B length.
assert ss1["PathOlean.EmbedLen"].get("olean") is True and not ss1["PathOlean.EmbedLen"].get("cached"), f"sym1 did not convert: {ss1['PathOlean.EmbedLen']}"
assert ss2["PathOlean.EmbedLen"].get("olean") is True and not ss2["PathOlean.EmbedLen"].get("cached"), f"sym2 did not convert: {ss2['PathOlean.EmbedLen']}"
assert ss2["PathOlean.FreshB"].get("status") == "built" and not ss2["PathOlean.FreshB"].get("cached") and not ss2["PathOlean.FreshB"].get("olean")
assert f"freshB.fileBytes={len_s2} pure=7" in (out / "po-sym-2.log").read_text(), f"po-sym-2 leaked sym-1 olean ({len_s1} vs {len_s2})"

# Settled dependency-set memo + editor (`ws_imports_up_to_date`) + CLI invalidation on stock .trace log change:
memo = json.loads((out / "po-dep-memo-before.json").read_text())
memo_paths = [f for f, _ in memo["files"]]
assert any(p.endswith("Base.trace") for p in memo_paths) and any(p.endswith("Base.olean") for p in memo_paths), f"memo missing stock files: {memo_paths}"
lsp_info = json.loads((out / "po-dep-lsp.log").read_text().splitlines()[-1])
assert lsp_info.get("saw_loading") is True, f"editor reused stale settled memo (saw_loading=False): {lsp_info}"
lsp_msgs = (out / "po-dep-lsp-Base.messages").read_text() if (out / "po-dep-lsp-Base.messages").is_file() else ""
assert "dep-log-v2" in lsp_msgs, f"editor did not reconvert Base with dep-log-v2 (Base.messages={lsp_msgs!r})"
d4 = {r["module"]: r for r in (json.loads(l) for l in (out / "po-dep-4.deps.status.jsonl").read_text().splitlines() if l.strip())}
assert d4["Base"].get("olean") is True and not d4["Base"].get("cached"), f"CLI did not reconvert Base after Base.trace v3 change: {d4}"
assert "dep-log-v3" in (out / "po-dep-4.log").read_text(), "CLI did not replay updated dep-log-v3"

print(f"A={len_a}, B={len_b}, cleanB={len_cl}, sym1={len_s1}, sym2={len_s2}, warm hits ok, --no-olean independent, settled dep memo CLI+LSP ok")
PY
)
row path-olean $(( $? == 0 )) "$po_detail"
rm -rf "$w/po-A" "$w/po-checkout-B" "$w/po-clean-B" "$w/po-sym-shared" "$w/po-sym-1" "$w/po-sym-checkout-2" "$w/po-dep" "$w/home-po-shared" "$w/home-po-clean" "$w/home-po-sym" "$w/home-po-dep"

# path-source: source-built derived-only values (direct utf8ByteSize, markLinear, propagateMark, realPath) isolate
# unequal-length checkouts without thrashing while preserving portable hits on path-independent modules.
make_path_src_ws() {
  local d=$1
  mkdir -p "$d/PathSrc"
  cp "$repo/leap/lean-meta/lean-toolchain" "$d/lean-toolchain"
  cat > "$d/lakefile.toml" <<'TOML'
name = "PathSrc"
defaultTargets = ["PathSrc"]

[[lean_lib]]
name = "PathSrc"
TOML
  cat > "$d/PathSrc.lean" <<'LEAN'
import PathSrc.Pure
import PathSrc.Macro
import PathSrc.UseDirect
import PathSrc.UseMarkLinear
import PathSrc.UsePropMark
import PathSrc.UseRealPath
import PathSrc.Obs
LEAN
  cat > "$d/PathSrc/Pure.lean" <<'LEAN'
namespace PathSrc
def pureVal : Nat := 11
end PathSrc
LEAN
  cat > "$d/PathSrc/Macro.lean" <<'LEAN'
import Lean
namespace PathSrc
open Lean Elab Term
elab "d_direct!" : term => return mkNatLit (← getFileName).utf8ByteSize
elab "d_mark!" : term => return mkNatLit (← getFileName).markLinear.utf8ByteSize
elab "d_prop!" : term => return mkNatLit (String.propagateMark (String.markLinear "seed") (← getFileName)).utf8ByteSize
elab "d_real!" : term => do return mkNatLit (← IO.FS.realPath (← getFileName)).toString.utf8ByteSize
end PathSrc
LEAN
  cat > "$d/PathSrc/UseDirect.lean" <<'LEAN'
import PathSrc.Macro
namespace PathSrc
def vDirect : Nat := d_direct!
end PathSrc
LEAN
  cat > "$d/PathSrc/UseMarkLinear.lean" <<'LEAN'
import PathSrc.Macro
namespace PathSrc
def vMark : Nat := d_mark!
end PathSrc
LEAN
  cat > "$d/PathSrc/UsePropMark.lean" <<'LEAN'
import PathSrc.Macro
namespace PathSrc
def vProp : Nat := d_prop!
end PathSrc
LEAN
  cat > "$d/PathSrc/UseRealPath.lean" <<'LEAN'
import PathSrc.Macro
namespace PathSrc
def vReal : Nat := d_real!
end PathSrc
LEAN
  cat > "$d/PathSrc/Obs.lean" <<'LEAN'
import PathSrc.Pure
import PathSrc.UseDirect
import PathSrc.UseMarkLinear
import PathSrc.UsePropMark
import PathSrc.UseRealPath
import Lean
namespace PathSrc
open Lean Elab Command
run_cmd logInfo m!"src.vals={vDirect},{vMark},{vProp},{vReal},{pureVal}"
end PathSrc
LEAN
}
make_path_src_ws "$w/ps-A"
make_path_src_ws "$w/ps-checkout-B"
HOME_NAME=ps-shared build ps-A "$w/ps-A" --no-olean; c_ps_a=$?
HOME_NAME=ps-shared build ps-B "$w/ps-checkout-B" --no-olean; c_ps_b=$?
cp "$w/ps-checkout-B/.lake/leap/build/status.jsonl" "$out/ps-B.status.jsonl"
rm -rf "$w/ps-checkout-B/.lake/leap" "$w/ps-A/.lake/leap"
HOME_NAME=ps-shared build ps-B-warm "$w/ps-checkout-B" --no-olean; c_ps_bw=$?
HOME_NAME=ps-shared build ps-A-warm "$w/ps-A" --no-olean; c_ps_aw=$?
ps_detail=$(python3 - "$w" "$out" "$c_ps_a" "$c_ps_b" "$c_ps_bw" "$c_ps_aw" <<'PY'
import json, sys
from pathlib import Path
w, out = Path(sys.argv[1]), Path(sys.argv[2])
codes = [int(x) for x in sys.argv[3:]]
if any(c != 0 for c in codes):
    print(f"FAIL nonzero exit codes {codes}"); sys.exit(1)
sb = {r["module"]: r for r in (json.loads(l) for l in (out / "ps-B.status.jsonl").read_text().splitlines() if l.strip())}
mods = ["UseDirect", "UseMarkLinear", "UsePropMark", "UseRealPath"]
la = [len(str(w / f"ps-A/PathSrc/{m}.lean")) for m in mods]
lb = [len(str(w / f"ps-checkout-B/PathSrc/{m}.lean")) for m in mods]
assert la != lb
assert sb["PathSrc.Pure"].get("cached") is True, "PathSrc.Pure must portably hit"
assert sb["PathSrc.Macro"].get("cached") is True, "PathSrc.Macro must portably hit"
for m in mods:
    assert not sb[f"PathSrc.{m}"].get("cached"), f"PathSrc.{m} must miss on first B"
want_b = f"src.vals={','.join(map(str, lb))},11"
want_a = f"src.vals={','.join(map(str, la))},11"
assert want_b in (out / "ps-B.log").read_text(), f"ps-B missing {want_b}"
assert want_b in (out / "ps-B-warm.log").read_text(), f"ps-B-warm missing {want_b}"
assert want_a in (out / "ps-A-warm.log").read_text(), f"ps-A-warm thrashed (missing {want_a})"
assert "Workspace modules up to date" in (out / "ps-B-warm.log").read_text() and "Workspace modules up to date" in (out / "ps-A-warm.log").read_text()
print(f"A={la}, B={lb}, Pure+Macro portable hits, all 4 derived modules isolated without thrash")
PY
)
row path-source $(( $? == 0 )) "$ps_detail"
rm -rf "$w/ps-A" "$w/ps-checkout-B" "$w/home-ps-shared"

# path-symlink: stock Lake parity for symlinked workspaces and individual symlinked `.lean` files with unequal
# adjacent `include_str` data, numeric-only observations, symlink retargeting while old targets remain on disk,
# portable cross-checkout `include_str` hits, editor (`leap serve`) direct+imported views, and `leap cache pack`
# transitive isolation.
mkdir -p "$w/psym-shared" "$w/psym-targets"
printf 'from-target-dir\n' > "$w/psym-shared/data.txt"
cat > "$w/psym-shared/Embed.lean" <<'LEAN'
import Lean
namespace SymPkg
open Lean Elab Term
elab "sym_file!" : term => return mkStrLit (← getFileName)
def theFile : String := sym_file!
def theData : String := (include_str "data.txt").trimAscii.toString
#eval IO.println s!"EMBED_FILE={theFile} EMBED_DATA={theData}"
end SymPkg
LEAN
cat > "$w/psym-shared/EmbedLen.lean" <<'LEAN'
import Lean
namespace SymPkg
open Lean Elab Term
elab "sym_len!" : term => return mkNatLit (← getFileName).utf8ByteSize
def theLen : Nat := sym_len!
end SymPkg
LEAN
cat > "$w/psym-shared/IncludeOnly.lean" <<'LEAN'
namespace SymPkg
def inclData : String := (include_str "data.txt").trimAscii.toString
end SymPkg
LEAN
cat > "$w/psym-targets/v1.lean" <<'LEAN'
import Lean
namespace SymPkg
open Lean Elab Term
elab "sym_real_len!" : term => do return mkNatLit (← IO.FS.realPath (← getFileName)).toString.utf8ByteSize
def realLen : Nat := sym_real_len!
end SymPkg
LEAN
cp "$w/psym-targets/v1.lean" "$w/psym-targets/longer-v2.lean"

make_psym_ws() {
  local d=$1 data_text=$2 use_links=$3
  mkdir -p "$d/SymPkg"
  cp "$repo/leap/lean-meta/lean-toolchain" "$d/lean-toolchain"
  cat > "$d/lakefile.toml" <<'TOML'
name = "SymPkg"
defaultTargets = ["SymPkg"]

[[lean_lib]]
name = "SymPkg"
TOML
  cat > "$d/SymPkg.lean" <<'LEAN'
import SymPkg.Pure
import SymPkg.Embed
import SymPkg.EmbedLen
import SymPkg.IncludeOnly
import SymPkg.Obs
LEAN
  cat > "$d/SymPkg/Pure.lean" <<'LEAN'
namespace SymPkg
def pureVal : Nat := 13
end SymPkg
LEAN
  cat > "$d/SymPkg/Obs.lean" <<'LEAN'
import SymPkg.Pure
import SymPkg.Embed
import SymPkg.EmbedLen
import SymPkg.IncludeOnly
import Lean
namespace SymPkg
open Lean Elab Command
run_cmd logInfo m!"OBS|FILE={theFile}|LEN={theLen}|DATA={theData}|INCL={inclData}|PURE={pureVal}"
end SymPkg
LEAN
  printf '%s\n' "$data_text" > "$d/SymPkg/data.txt"
  if [ "$use_links" = 1 ]; then
    ln -s "$w/psym-shared/Embed.lean" "$d/SymPkg/Embed.lean"
    ln -s "$w/psym-shared/EmbedLen.lean" "$d/SymPkg/EmbedLen.lean"
    ln -s "$w/psym-shared/IncludeOnly.lean" "$d/SymPkg/IncludeOnly.lean"
  else
    cp "$w/psym-shared/Embed.lean" "$d/SymPkg/Embed.lean"
    cp "$w/psym-shared/EmbedLen.lean" "$d/SymPkg/EmbedLen.lean"
    cp "$w/psym-shared/IncludeOnly.lean" "$d/SymPkg/IncludeOnly.lean"
  fi
}

# 1. Symlinked workspace (psym-link -> psym-real): stock Lake vs clean Leap + warm hit across link/real.
make_psym_ws "$w/psym-real" "from-real-ws" 0
ln -s "$w/psym-real" "$w/psym-link"
(cd "$w/psym-link" && "$TC/lake" build SymPkg) > "$out/psym-lake-linkws.log" 2>&1; c_sym_lkl=$?
HOME_NAME=psym-linkws build psym-linkws "$w/psym-link" --no-olean; c_sym_lwl=$?
rm -rf "$w/psym-real/.lake/leap"
HOME_NAME=psym-linkws build psym-realws-warm "$w/psym-real" --no-olean; c_sym_lwr=$?

# 2. Individual symlinked `.lean` files with unequal adjacent `data.txt`: stock Lake vs clean Leap + portable cross-checkout hit + warm hits.
make_psym_ws "$w/psym-ws-1" "from-ws-1" 1
make_psym_ws "$w/psym-ws-checkout-2" "from-ws-2" 1
make_psym_ws "$w/psym-ws-3" "from-ws-1" 1
(cd "$w/psym-ws-1" && "$TC/lake" build SymPkg) > "$out/psym-lake-ws1.log" 2>&1; c_sym_lk1=$?
(cd "$w/psym-ws-checkout-2" && "$TC/lake" build SymPkg) > "$out/psym-lake-ws2.log" 2>&1; c_sym_lk2=$?
HOME_NAME=psym-shared build psym-ws1 "$w/psym-ws-1" --no-olean; c_sym_w1=$?
HOME_NAME=psym-shared build psym-ws3 "$w/psym-ws-3" --no-olean; c_sym_w3=$?
cp "$w/psym-ws-3/.lake/leap/build/status.jsonl" "$out/psym-ws3.status.jsonl" 2>/dev/null || true
HOME_NAME=psym-shared build psym-ws2 "$w/psym-ws-checkout-2" --no-olean; c_sym_w2=$?
cp "$w/psym-ws-checkout-2/.lake/leap/build/status.jsonl" "$out/psym-ws2.status.jsonl" 2>/dev/null || true
rm -rf "$w/psym-ws-1/.lake/leap" "$w/psym-ws-checkout-2/.lake/leap"
HOME_NAME=psym-shared build psym-ws2-warm "$w/psym-ws-checkout-2" --no-olean; c_sym_w2w=$?
HOME_NAME=psym-shared build psym-ws1-warm "$w/psym-ws-1" --no-olean; c_sym_w1w=$?
cp "$w/psym-ws-1/.lake/leap/build/status.jsonl" "$out/psym-ws1-warm.status.jsonl" 2>/dev/null || true

# 3. Retargeting both `.lean` source symlink (identical bytes!) and adjacent `data.txt` symlink while old targets remain on disk.
mkdir -p "$w/psym-ret/SymPkg"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-ret/lean-toolchain"
cat > "$w/psym-ret/lakefile.toml" <<'TOML'
name = "SymPkg"
defaultTargets = ["SymPkg"]

[[lean_lib]]
name = "SymPkg"
TOML
printf 'ret-v1\n' > "$w/psym-ret/d1.txt"
printf 'ret-v2\n' > "$w/psym-ret/d2.txt"
ln -s "../d1.txt" "$w/psym-ret/SymPkg/data.txt"
ln -s "$w/psym-shared/IncludeOnly.lean" "$w/psym-ret/SymPkg/IncludeOnly.lean"
ln -s "$w/psym-targets/v1.lean" "$w/psym-ret/SymPkg/RealObs.lean"
cat > "$w/psym-ret/SymPkg.lean" <<'LEAN'
import SymPkg.IncludeOnly
import SymPkg.RealObs
import Lean
namespace SymPkg
open Lean Elab Command
run_cmd logInfo m!"RET|INCL={inclData}|REALLEN={realLen}"
end SymPkg
LEAN
HOME_NAME=psym-ret build psym-ret-1 "$w/psym-ret" --no-olean; c_sym_r1=$?
ln -sfn "../d2.txt" "$w/psym-ret/SymPkg/data.txt"
ln -sfn "$w/psym-targets/longer-v2.lean" "$w/psym-ret/SymPkg/RealObs.lean"
HOME_NAME=psym-ret build psym-ret-2 "$w/psym-ret" --no-olean; c_sym_r2=$?
cp "$w/psym-ret/.lake/leap/build/status.jsonl" "$out/psym-ret-2.status.jsonl" 2>/dev/null || true

# 4. Editor (`leap serve`): direct open of symlinked `SymPkg/Embed.lean` + open of `SymPkg/Obs.lean` importing symlinked modules.
HOME="$w/home-psym-shared" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  python3 - "$BIN" "$w/psym-ws-checkout-2" > "$out/psym-lsp.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time
bin_path, ws_dir = sys.argv[1], pathlib.Path(sys.argv[2])
def open_and_collect(target_rel):
    target = ws_dir / target_rel
    uri = "file://" + str(target)
    text = target.read_text()
    proc = subprocess.Popen(
        ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
        cwd=str(ws_dir), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
    )
    def send(msg):
        body = json.dumps(msg).encode("utf-8")
        proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
        proc.stdin.flush()
    rx = bytearray()
    def recv(deadline):
        while True:
            sep = rx.find(b"\r\n\r\n")
            if sep != -1:
                hdrs = {}
                for line in rx[:sep].decode("ascii", "replace").split("\r\n"):
                    k, _, v = line.partition(":")
                    hdrs[k.strip().lower()] = v.strip()
                n = int(hdrs.get("content-length", "0"))
                end = sep + 4 + n
                if len(rx) >= end:
                    body = bytes(rx[sep + 4:end]); del rx[:end]
                    return json.loads(body.decode("utf-8"))
            rem = deadline - time.time()
            if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
                return None
            chunk = os.read(proc.stdout.fileno(), 65536)
            if not chunk: return None
            rx.extend(chunk)
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": "file://" + str(ws_dir), "capabilities": {}}})
    deadline = time.time() + 90
    while (m := recv(deadline)) is not None:
        if m.get("id") == 1: break
    send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
    send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text},
        "dependencyBuildMode": "always",
    }})
    diags, saw_progress, saw_empty, done = [], False, False, False
    while time.time() < deadline:
        m = recv(deadline)
        if m is None: break
        method = m.get("method")
        if method == "textDocument/publishDiagnostics" and m["params"].get("uri") == uri:
            diags = m["params"].get("diagnostics", [])
            if saw_empty:
                done = True; break
        elif method == "$/lean/fileProgress" and m["params"].get("textDocument", {}).get("uri") == uri:
            pl = m["params"].get("processing", [])
            if any(p.get("kind", 1) == 1 for p in pl):
                saw_progress = True; saw_empty = False
            else:
                saw_empty = True
                if saw_progress or diags or any(p.get("kind") == 2 for p in pl):
                    done = True; break
    send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
    send({"jsonrpc": "2.0", "method": "exit", "params": None})
    try: proc.wait(timeout=10)
    except subprocess.TimeoutExpired: proc.kill()
    return {"done": done, "messages": [d.get("message", "") for d in diags], "errors": [d.get("message", "") for d in diags if d.get("severity", 1) == 1]}
direct = open_and_collect("SymPkg/Embed.lean")
imported = open_and_collect("SymPkg/Obs.lean")
print(json.dumps({"direct": direct, "imported": imported}))
sys.exit(0 if direct["done"] and imported["done"] else 1)
PY
c_sym_lsp=$?

# 5. Release dependency `leap cache pack` isolation on symlinked dependency modules (portable IncludeOnly kept,
# path-dependent EmbedLen + transitive UsesEmbed omitted).
mkdir -p "$w/psym-pack/dep-repo/SymDep" "$w/psym-pack/app/App" "$w/psym-pack/out"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-pack/dep-repo/lean-toolchain"
cat > "$w/psym-pack/dep-repo/lakefile.toml" <<'TOML'
name = "SymDep"
defaultTargets = ["SymDep"]

[[lean_lib]]
name = "SymDep"
TOML
cat > "$w/psym-pack/dep-repo/SymDep/Pure.lean" <<'LEAN'
namespace SymDep
def depPure : Nat := 5
end SymDep
LEAN
printf 'from-dep-dir\n' > "$w/psym-pack/dep-repo/SymDep/data.txt"
ln -s "$w/psym-shared/IncludeOnly.lean" "$w/psym-pack/dep-repo/SymDep/IncludeOnly.lean"
ln -s "$w/psym-shared/EmbedLen.lean" "$w/psym-pack/dep-repo/SymDep/EmbedLen.lean"
cat > "$w/psym-pack/dep-repo/SymDep/UsesEmbed.lean" <<'LEAN'
import SymDep.EmbedLen
namespace SymDep
def usesLen : Nat := SymPkg.theLen + 1
end SymDep
LEAN
cat > "$w/psym-pack/dep-repo/SymDep.lean" <<'LEAN'
import SymDep.Pure
import SymDep.IncludeOnly
import SymDep.EmbedLen
import SymDep.UsesEmbed
LEAN
(cd "$w/psym-pack/dep-repo" && git init -q && git config user.email t@t && git config user.name t && git add -A && git commit -qm init)
dep_rev=$(git -C "$w/psym-pack/dep-repo" rev-parse HEAD)
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-pack/app/lean-toolchain"
cat > "$w/psym-pack/app/lakefile.toml" <<TOML
name = "App"
defaultTargets = ["App"]

[[require]]
name = "SymDep"
git = "$w/psym-pack/dep-repo"
rev = "$dep_rev"

[[lean_lib]]
name = "App"
TOML
cat > "$w/psym-pack/app/App.lean" <<'LEAN'
import SymDep
def appVal : Nat := SymDep.depPure + SymDep.usesLen
LEAN
HOME_NAME=psym-pack build psym-pack-build "$w/psym-pack/app" --no-olean; c_sym_pb=$?
HOME="$w/home-psym-pack" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  bash -c 'cd "$1" && exec -a leap "$2" cache pack "$3" SymDep' _ "$w/psym-pack/app" "$BIN" "$w/psym-pack/out" \
  > "$out/psym-pack.log" 2>&1; c_sym_pk=$?

# 6. Symlinked package dir (`ws/Pkg -> external/Pkg`) reading workspace-relative `data.txt` (`IO.FS.readFile "data.txt"`)
# both directly and as a dependency (verifying `dependency-set.json` stamps `ws/data.txt`, not `external/data.txt`),
# plus portable reuse from a real directory into a symlinked directory.
mkdir -p "$w/psym-cwd/ext/CwdPkg" "$w/psym-cwd/ws-sym" "$w/psym-cwd/ws-real/CwdPkg"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-cwd/ws-sym/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-cwd/ws-real/lean-toolchain"
cat > "$w/psym-cwd/ext/CwdPkg/ReadCwd.lean" <<'LEAN'
import Lean
namespace CwdPkg
open Lean Elab Term
elab "read_cwd_data!" : term => do
  return mkStrLit (← IO.FS.readFile "data.txt").trimAscii.toString
def cwdData : String := read_cwd_data!
#eval IO.println s!"CWDDATA={cwdData}"
end CwdPkg
LEAN
cp "$w/psym-cwd/ext/CwdPkg/ReadCwd.lean" "$w/psym-cwd/ws-real/CwdPkg/ReadCwd.lean"
for d in "$w/psym-cwd/ws-sym" "$w/psym-cwd/ws-real"; do
  cat > "$d/lakefile.toml" <<'TOML'
name = "CwdPkg"
defaultTargets = ["CwdPkg"]

[[lean_lib]]
name = "CwdPkg"
TOML
  cat > "$d/CwdPkg.lean" <<'LEAN'
import CwdPkg.ReadCwd
LEAN
done
ln -s "$w/psym-cwd/ext/CwdPkg" "$w/psym-cwd/ws-sym/CwdPkg"
printf 'A\n' > "$w/psym-cwd/ext/data.txt"
printf 'A\n' > "$w/psym-cwd/ws-sym/data.txt"
printf 'A\n' > "$w/psym-cwd/ws-real/data.txt"
# Record in ws-real (real dir), then build ws-sym (symlinked dir) with A -> portable hit; then change ONLY
# ws-sym/data.txt to B while ext/data.txt stays A -> MUST MISS and observe B (never external/data.txt).
HOME_NAME=psym-cwd build psym-cwd-real "$w/psym-cwd/ws-real" --no-olean; c_sym_cr=$?
HOME_NAME=psym-cwd build psym-cwd-sym1 "$w/psym-cwd/ws-sym" --no-olean; c_sym_cs1=$?
cp "$w/psym-cwd/ws-sym/.lake/leap/build/status.jsonl" "$out/psym-cwd-sym1.status.jsonl" 2>/dev/null || true
printf 'B\n' > "$w/psym-cwd/ws-sym/data.txt"
HOME_NAME=psym-cwd build psym-cwd-sym2 "$w/psym-cwd/ws-sym" --no-olean; c_sym_cs2=$?
cp "$w/psym-cwd/ws-sym/.lake/leap/build/status.jsonl" "$out/psym-cwd-sym2.status.jsonl" 2>/dev/null || true
# Also verify `dependency-set.json` memo stamps `ws/data.txt` (not `ext/data.txt`) for a dependency whose
# package directory is a symlink (`ws-dep-app/dep-pkg/CwdPkg -> ext/CwdPkg`):
mkdir -p "$w/psym-cwd/dep-pkg" "$w/psym-cwd/app"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-cwd/dep-pkg/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-cwd/app/lean-toolchain"
cat > "$w/psym-cwd/dep-pkg/lakefile.toml" <<'TOML'
name = "CwdPkg"
defaultTargets = ["CwdPkg"]

[[lean_lib]]
name = "CwdPkg"
TOML
ln -s "$w/psym-cwd/ext/CwdPkg" "$w/psym-cwd/dep-pkg/CwdPkg"
cat > "$w/psym-cwd/dep-pkg/CwdPkg.lean" <<'LEAN'
import CwdPkg.ReadCwd
LEAN
cat > "$w/psym-cwd/app/lakefile.toml" <<'TOML'
name = "CwdApp"
defaultTargets = ["CwdApp"]

[[require]]
name = "CwdPkg"
path = "../dep-pkg"

[[lean_lib]]
name = "CwdApp"
TOML
cat > "$w/psym-cwd/app/CwdApp.lean" <<'LEAN'
import CwdPkg.ReadCwd
import Lean
open Lean Elab Command
run_cmd logInfo m!"APPCWD={CwdPkg.cwdData}"
LEAN
printf 'A\n' > "$w/psym-cwd/app/data.txt"
find "$w/psym-cwd" -type f -exec touch -d '10 seconds ago' {} +
HOME_NAME=psym-cwd-dep build psym-cwd-app1 "$w/psym-cwd/app" --no-olean; c_sym_ca1=$?
HOME_NAME=psym-cwd-dep build psym-cwd-app2 "$w/psym-cwd/app" --no-olean; c_sym_ca2=$?
cp "$w/psym-cwd/app/.lake/leap/dependency-set.json" "$out/psym-cwd-app-memo.json" 2>/dev/null || true
printf 'B\n' > "$w/psym-cwd/app/data.txt"
HOME_NAME=psym-cwd-dep build psym-cwd-app3 "$w/psym-cwd/app" --no-olean; c_sym_ca3=$?

# 7. Default library `LibA` (`srcDir = "srcA"`) and non-default library `LibB` (`srcDir = "srcB"`) symlinking to one
# shared file with distinct adjacent data: cold vs warm-after-A `leap lean srcB/LibB/M.lean` and `leap serve` MUST
# choose `LibB` (`from-B`), never hijacking to cached default `LibA` (`from-A`).
mkdir -p "$w/psym-nd/shared" "$w/psym-nd/ws/srcA/LibA" "$w/psym-nd/ws/srcB/LibB"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-nd/ws/lean-toolchain"
cat > "$w/psym-nd/ws/lakefile.toml" <<'TOML'
name = "NonDef"
defaultTargets = ["LibA"]

[[lean_lib]]
name = "LibA"
srcDir = "srcA"

[[lean_lib]]
name = "LibB"
srcDir = "srcB"
TOML
cat > "$w/psym-nd/shared/M.lean" <<'LEAN'
import Lean
open Lean Elab Term
elab "nd_info!" : term => do
  let f ← getFileName
  let m := (← getEnv).mainModule
  return mkStrLit s!"MOD={m}|FILE={f}"
def info : String := nd_info!
def adj : String := (include_str "data.txt").trimAscii.toString
#eval IO.println s!"ND|{info}|ADJ={adj}"
LEAN
printf 'from-target\n' > "$w/psym-nd/shared/data.txt"
printf 'from-A\n' > "$w/psym-nd/ws/srcA/LibA/data.txt"
printf 'from-B\n' > "$w/psym-nd/ws/srcB/LibB/data.txt"
ln -s "$w/psym-nd/shared/M.lean" "$w/psym-nd/ws/srcA/LibA/M.lean"
ln -s "$w/psym-nd/shared/M.lean" "$w/psym-nd/ws/srcB/LibB/M.lean"
cat > "$w/psym-nd/ws/srcA/LibA.lean" <<'LEAN'
import LibA.M
LEAN
cat > "$w/psym-nd/ws/srcB/LibB.lean" <<'LEAN'
import LibB.M
LEAN
# Cold `leap lean srcB/LibB/M.lean` (no cached default plan yet):
mkdir -p "$w/home-psym-nd/.cache/leap/toolchains"
ln -sfn "$set" "$w/home-psym-nd/.cache/leap/toolchains/$LEAN_ELAN"
HOME="$w/home-psym-nd" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  bash -c 'cd "$1" && exec -a leap "$2" lean srcB/LibB/M.lean' _ "$w/psym-nd/ws" "$BIN" \
  > "$out/psym-nd-cold.log" 2>&1; c_sym_ndc=$?
# Now warm default target `LibA` ONLY, then run warm `leap lean srcB/LibB/M.lean` AND open `srcB/LibB/M.lean` in LSP:
rm -rf "$w/psym-nd/ws/.lake/leap"
HOME_NAME=psym-nd build psym-nd-warmA "$w/psym-nd/ws" --no-olean; c_sym_nda=$?
HOME="$w/home-psym-nd" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  bash -c 'cd "$1" && exec -a leap "$2" lean srcB/LibB/M.lean' _ "$w/psym-nd/ws" "$BIN" \
  > "$out/psym-nd-warm.log" 2>&1; c_sym_ndw=$?
HOME="$w/home-psym-nd" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  python3 - "$BIN" "$w/psym-nd/ws" > "$out/psym-nd-lsp.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time
bin_path, ws_dir = sys.argv[1], pathlib.Path(sys.argv[2])
target = ws_dir / "srcB/LibB/M.lean"
uri = "file://" + str(target)
proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
)
def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()
rx = bytearray()
def recv(deadline):
    while True:
        sep = rx.find(b"\r\n\r\n")
        if sep != -1:
            hdrs = {}
            for line in rx[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                hdrs[k.strip().lower()] = v.strip()
            n = int(hdrs.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx) >= end:
                body = bytes(rx[sep + 4:end]); del rx[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk: return None
        rx.extend(chunk)
send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": "file://" + str(ws_dir), "capabilities": {}}})
deadline = time.time() + 90
while (m := recv(deadline)) is not None:
    if m.get("id") == 1: break
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
    "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": target.read_text()},
    "dependencyBuildMode": "always",
}})
diags, saw_progress, saw_empty, done = [], False, False, False
while time.time() < deadline:
    m = recv(deadline)
    if m is None: break
    method = m.get("method")
    if method == "textDocument/publishDiagnostics" and m["params"].get("uri") == uri:
        diags = m["params"].get("diagnostics", [])
        if saw_empty:
            done = True; break
    elif method == "$/lean/fileProgress" and m["params"].get("textDocument", {}).get("uri") == uri:
        pl = m["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in pl):
            saw_progress = True; saw_empty = False
        else:
            saw_empty = True
            if saw_progress or diags or any(p.get("kind") == 2 for p in pl):
                done = True; break
send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try: proc.wait(timeout=10)
except subprocess.TimeoutExpired: proc.kill()
print(json.dumps({"done": done, "messages": [d.get("message", "") for d in diags], "errors": [d.get("message", "") for d in diags if d.get("severity", 1) == 1]}))
sys.exit(0 if done else 1)
PY
c_sym_ndl=$?

# 8. Temporary `IO.Process.setCurrentDir` into `sub` before relative reads (positive AND absent) with decoy at
# workspace root: must decline caching so editing/creating the actual `sub/...` file after warmup is never masked
# by the decoy at `ws/...`.
mkdir -p "$w/psym-cd/ws/CdPkg" "$w/psym-cd/ws/sub"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/psym-cd/ws/lean-toolchain"
cat > "$w/psym-cd/ws/lakefile.toml" <<'TOML'
name = "CdPkg"
defaultTargets = ["CdPkg"]

[[lean_lib]]
name = "CdPkg"
TOML
printf 'decoy\n' > "$w/psym-cd/ws/data.txt"
printf 'sub-v1\n' > "$w/psym-cd/ws/sub/data.txt"
cat > "$w/psym-cd/ws/CdPkg/Pos.lean" <<'LEAN'
import Lean
namespace CdPkg
open Lean Elab Term
elab "cd_pos!" : term => do
  let orig ← IO.currentDir
  IO.Process.setCurrentDir (orig / "sub")
  let txt ← try IO.FS.readFile "data.txt" finally IO.Process.setCurrentDir orig
  return mkStrLit txt.trimAscii.toString
def posVal : String := cd_pos!
#eval IO.println s!"CDPOS={posVal}"
end CdPkg
LEAN
cat > "$w/psym-cd/ws/CdPkg/Absent.lean" <<'LEAN'
import Lean
namespace CdPkg
open Lean Elab Term
elab "cd_absent!" : term => do
  let orig ← IO.currentDir
  IO.Process.setCurrentDir (orig / "sub")
  let txt ← try
      let s ← IO.FS.readFile "opt.txt"
      pure s.trimAscii.toString
    catch _ => pure "missing"
    finally IO.Process.setCurrentDir orig
  return mkStrLit txt
def absentVal : String := cd_absent!
#eval IO.println s!"CDABS={absentVal}"
end CdPkg
LEAN
cat > "$w/psym-cd/ws/CdPkg/AbsentHandle.lean" <<'LEAN'
import Lean
namespace CdPkg
open Lean Elab Term
elab "cd_absent_handle!" : term => do
  let orig ← IO.currentDir
  IO.Process.setCurrentDir (orig / "sub")
  let txt ← try
      let h ← IO.FS.Handle.mk "opt2.txt" .read
      let s ← h.readToEnd
      pure s.trimAscii.toString
    catch _ => pure "missing2"
    finally IO.Process.setCurrentDir orig
  return mkStrLit txt
def absentHandleVal : String := cd_absent_handle!
#eval IO.println s!"CDABSH={absentHandleVal}"
end CdPkg
LEAN
cat > "$w/psym-cd/ws/CdPkg/SymlinkMeta.lean" <<'LEAN'
import Lean
namespace CdPkg
open Lean Elab Term
elab "lstat_probe!" : term => do
  let txt ← try
      let m ← System.FilePath.symlinkMetadata "dangling.txt"
      pure (if m.type == .symlink then "dangling-link" else "other")
    catch _ => pure "absent"
  return mkStrLit txt
def lstatVal : String := lstat_probe!
#eval IO.println s!"LSTAT={lstatVal}"
end CdPkg
LEAN
cat > "$w/psym-cd/ws/CdPkg.lean" <<'LEAN'
import CdPkg.Pos
import CdPkg.Absent
import CdPkg.AbsentHandle
import CdPkg.SymlinkMeta
LEAN
HOME_NAME=psym-cd build psym-cd-1 "$w/psym-cd/ws" --no-olean; c_sym_cd1=$?
printf 'sub-v2\n' > "$w/psym-cd/ws/sub/data.txt"
printf 'created\n' > "$w/psym-cd/ws/sub/opt.txt"
printf 'created2\n' > "$w/psym-cd/ws/sub/opt2.txt"
ln -s "does-not-exist-target" "$w/psym-cd/ws/dangling.txt"
HOME_NAME=psym-cd build psym-cd-2 "$w/psym-cd/ws" --no-olean; c_sym_cd2=$?

psym_detail=$(python3 - "$w" "$out" "$c_sym_lkl" "$c_sym_lwl" "$c_sym_lwr" \
  "$c_sym_lk1" "$c_sym_lk2" "$c_sym_w1" "$c_sym_w2" "$c_sym_w3" "$c_sym_w1w" "$c_sym_w2w" \
  "$c_sym_r1" "$c_sym_r2" "$c_sym_lsp" "$c_sym_pb" "$c_sym_pk" \
  "$c_sym_cr" "$c_sym_cs1" "$c_sym_cs2" "$c_sym_ca1" "$c_sym_ca2" "$c_sym_ca3" \
  "$c_sym_ndc" "$c_sym_nda" "$c_sym_ndw" "$c_sym_ndl" "$c_sym_cd1" "$c_sym_cd2" <<'PY'
import json, re, sys
from pathlib import Path
w, out = Path(sys.argv[1]), Path(sys.argv[2])
codes = [int(x) for x in sys.argv[3:]]
if any(c != 0 for c in codes):
    print(f"FAIL nonzero exit codes {codes}"); sys.exit(1)

def extract_obs(log_name):
    txt = (out / f"{log_name}.log").read_text()
    m = re.search(r"OBS\|FILE=([^|\n]+)\|LEN=(\d+)\|DATA=([^|\n]+)\|INCL=([^|\n]+)\|PURE=(\d+)", txt)
    assert m, f"missing OBS line in {log_name}.log"
    return m.group(0), m.groups()

def status(name):
    return {r["module"]: r for r in (json.loads(l) for l in (out / f"{name}.status.jsonl").read_text().splitlines() if l.strip())}

# 1. Symlinked workspace: exact parity with Stock Lake + warm reuse across link/real.
lk_l, lk_lg = extract_obs("psym-lake-linkws")
lp_l, _ = extract_obs("psym-linkws")
lp_rw, _ = extract_obs("psym-realws-warm")
assert lp_l == lk_l, f"link-ws mismatch: leap={lp_l} vs stock={lk_l}"
assert lk_lg[0] == str(w / "psym-real/SymPkg/Embed.lean"), f"unexpected real-ws path: {lk_lg}"
assert lp_rw == lk_l and "Workspace modules up to date" in (out / "psym-realws-warm.log").read_text()

# 2. Individual symlinked `.lean` files with unequal adjacent `data.txt`: exact Stock Lake parity + portable cross-checkout hit + no thrash.
lk1, lk1g = extract_obs("psym-lake-ws1")
lk2, lk2g = extract_obs("psym-lake-ws2")
lp1, _ = extract_obs("psym-ws1")
lp2, _ = extract_obs("psym-ws2")
lp3, lp3g = extract_obs("psym-ws3")
lp1w, _ = extract_obs("psym-ws1-warm")
lp2w, _ = extract_obs("psym-ws2-warm")
assert lp1 == lk1, f"ws1 mismatch: leap={lp1} vs stock={lk1}"
assert lp2 == lk2, f"ws2 mismatch: leap={lp2} vs stock={lk2}"
assert lk1g[0] == str(w / "psym-ws-1/SymPkg/Embed.lean") and lk1g[2] == "from-ws-1" and lk1g[3] == "from-ws-1"
assert lk2g[0] == str(w / "psym-ws-checkout-2/SymPkg/Embed.lean") and lk2g[2] == "from-ws-2" and lk2g[3] == "from-ws-2"
assert lp3g[0] == str(w / "psym-ws-3/SymPkg/Embed.lean") and lp3g[2] == "from-ws-1" and lp3g[3] == "from-ws-1"
assert "from-target-dir" not in (out / "psym-ws1.log").read_text() and "from-target-dir" not in (out / "psym-ws2.log").read_text()
s2, s3 = status("psym-ws2"), status("psym-ws3")
assert s2["SymPkg.Pure"].get("cached") is True, "ws2 Pure must portably hit"
assert not s2["SymPkg.Embed"].get("cached") and not s2["SymPkg.EmbedLen"].get("cached") and not s2["SymPkg.IncludeOnly"].get("cached"), f"ws2 must rebuild Embed/EmbedLen/IncludeOnly: {s2}"
assert s3["SymPkg.Pure"].get("cached") is True and s3["SymPkg.IncludeOnly"].get("cached") is True, f"ws3 Pure+IncludeOnly must portably hit from ws1: {s3}"
assert not s3["SymPkg.Embed"].get("cached") and not s3["SymPkg.EmbedLen"].get("cached"), f"ws3 Embed/EmbedLen must rebuild: {s3}"
assert lp1w == lk1 and lp2w == lk2
assert "Workspace modules up to date" in (out / "psym-ws2-warm.log").read_text(), "ws2-warm did not hit all cached modules"
s1w = status("psym-ws1-warm")
assert s1w["SymPkg.Pure"].get("cached") is True and s1w["SymPkg.Embed"].get("cached") is True and s1w["SymPkg.EmbedLen"].get("cached") is True, f"ws1-warm thrashed path-dependent modules: {s1w}"

# 3. Retargeting both `.lean` source symlink (identical bytes) and `data.txt` symlink while old targets remain on disk.
r1_txt = (out / "psym-ret-1.log").read_text()
r2_txt = (out / "psym-ret-2.log").read_text()
v1_len = len(str(w / "psym-targets/v1.lean"))
v2_len = len(str(w / "psym-targets/longer-v2.lean"))
assert v1_len != v2_len
assert f"RET|INCL=ret-v1|REALLEN={v1_len}" in r1_txt, f"ret-1 wrong: {r1_txt}"
assert f"RET|INCL=ret-v2|REALLEN={v2_len}" in r2_txt, f"ret-2 stale after retarget: {r2_txt}"
sr2 = status("psym-ret-2")
assert not sr2["SymPkg.IncludeOnly"].get("cached") and not sr2["SymPkg.RealObs"].get("cached"), f"retarget hit stale cache: {sr2}"
assert (w / "psym-ret/d1.txt").is_file() and (w / "psym-targets/v1.lean").is_file(), "old targets must still exist on disk"

# 4. Editor (`leap serve`): direct symlinked file AND imported symlinked modules match Stock Lake / CLI.
lsp = json.loads((out / "psym-lsp.log").read_text().splitlines()[-1])
assert not lsp["direct"]["errors"] and not lsp["imported"]["errors"], f"lsp errors: {lsp}"
direct_all = "\n".join(lsp["direct"]["messages"])
imported_all = "\n".join(lsp["imported"]["messages"])
assert f"EMBED_FILE={w / 'psym-ws-checkout-2/SymPkg/Embed.lean'} EMBED_DATA=from-ws-2" in direct_all, f"lsp direct wrong: {direct_all}"
assert "from-target-dir" not in direct_all and "psym-shared" not in direct_all
assert lk2 in imported_all, f"lsp imported mismatch: want {lk2}, got {imported_all}"

# 5. Release dependency pack isolation: Pure + IncludeOnly (2 modules) packed, EmbedLen + UsesEmbed + SymDep (3 path-dependent) omitted.
pack_txt = (out / "psym-pack.log").read_text()
assert "2 modules, 3 path-dependent omitted" in pack_txt, f"unexpected pack output: {pack_txt}"

# 6. Symlinked package dir (`ws/Pkg -> ext/Pkg`) workspace-relative read (`data.txt`): portable hit from real dir
# with A, then changing ONLY ws-sym/data.txt -> B (while ext/data.txt stays A) MUST miss and observe B.
assert "CWDDATA=A" in (out / "psym-cwd-real.log").read_text()
assert "CWDDATA=A" in (out / "psym-cwd-sym1.log").read_text()
assert status("psym-cwd-sym1")["CwdPkg.ReadCwd"].get("cached") is True, "portable cwd read from real dir into symlinked dir should hit when ws-sym/data.txt == A"
assert "CWDDATA=B" in (out / "psym-cwd-sym2.log").read_text(), "ws-sym/data.txt change A->B missed (stale external/data.txt?)"
assert not status("psym-cwd-sym2")["CwdPkg.ReadCwd"].get("cached"), "CwdPkg.ReadCwd must rebuild when ws-sym/data.txt changes to B"
cwd_memo = json.loads((out / "psym-cwd-app-memo.json").read_text())
cwd_memo_paths = [f for f, _ in cwd_memo["files"]]
assert str(w / "psym-cwd/app/data.txt") in cwd_memo_paths, f"dependency-set memo missing app/data.txt: {cwd_memo_paths}"
assert str(w / "psym-cwd/ext/data.txt") not in cwd_memo_paths, f"dependency-set memo stamped wrong ext/data.txt: {cwd_memo_paths}"
assert "APPCWD=A" in (out / "psym-cwd-app2.log").read_text()
assert "APPCWD=B" in (out / "psym-cwd-app3.log").read_text(), "settled dependency-set memo failed to invalidate on app/data.txt A->B"

# 7. Default LibA (srcDir=srcA) vs non-default LibB (srcDir=srcB) symlinking to one file: cold/warm `leap lean`
# and `leap serve` MUST choose LibB (from-B), never hijacking to warmed default LibA (from-A).
want_a = f"ND|MOD=LibA.M|FILE={w / 'psym-nd/ws/srcA/LibA/M.lean'}|ADJ=from-A"
want_b = f"ND|MOD=LibB.M|FILE={w / 'psym-nd/ws/srcB/LibB/M.lean'}|ADJ=from-B"
assert want_b in (out / "psym-nd-cold.log").read_text(), f"cold leap lean LibB wrong: {(out / 'psym-nd-cold.log').read_text()}"
assert want_a in (out / "psym-nd-warmA.log").read_text(), f"warm LibA wrong: {(out / 'psym-nd-warmA.log').read_text()}"
assert want_b in (out / "psym-nd-warm.log").read_text(), f"warm-after-A leap lean LibB hijacked: {(out / 'psym-nd-warm.log').read_text()}"
ndl = json.loads((out / "psym-nd-lsp.log").read_text().splitlines()[-1])
assert not ndl["errors"], f"non-default LibB LSP errors: {ndl}"
assert want_b in "\n".join(ndl["messages"]), f"non-default LibB LSP hijacked: {ndl}"

# 8. Temporary `IO.Process.setCurrentDir` positive + absent (`readFile` and `Handle.mk`) reads with workspace-root decoy,
# plus `symlinkMetadata` (`lstat`) absent -> dangling symlink:
cd1 = (out / "psym-cd-1.log").read_text()
cd2 = (out / "psym-cd-2.log").read_text()
assert "CDPOS=sub-v1" in cd1 and "CDABS=missing" in cd1 and "CDABSH=missing2" in cd1 and "LSTAT=absent" in cd1, f"psym-cd-1 wrong: {cd1}"
assert "CDPOS=sub-v2" in cd2, f"psym-cd-2 stale after sub/data.txt edit (decoy ws/data.txt masked?): {cd2}"
assert "CDABS=created" in cd2, f"psym-cd-2 stale after sub/opt.txt creation (readFile/metadata ENOENT missed?): {cd2}"
assert "CDABSH=created2" in cd2, f"psym-cd-2 stale after sub/opt2.txt creation (Handle.mk ENOENT missed?): {cd2}"
assert "LSTAT=dangling-link" in cd2, f"psym-cd-2 stale after dangling symlink replaced absent path (lstat cached?): {cd2}"

print(f"link-ws/ws1/ws2 exact Lake parity, ws3 portable include_str hit, retarget v1({v1_len})->v2({v2_len}) ok, LSP direct+import ok, pack 2+3 omitted ok, symdir cwd A->B ok, non-default srcDir cold+warm+LSP ok, setCurrentDir decoy ok")
PY
)
row path-symlink $(( $? == 0 )) "$psym_detail"
rm -rf "$w/psym-shared" "$w/psym-targets" "$w/psym-real" "$w/psym-link" "$w/psym-ws-1" "$w/psym-ws-checkout-2" "$w/psym-ws-3" "$w/psym-ret" "$w/psym-pack" "$w/psym-cwd" "$w/psym-nd" "$w/psym-cd" "$w/home-psym-linkws" "$w/home-psym-shared" "$w/home-psym-ret" "$w/home-psym-pack" "$w/home-psym-cwd" "$w/home-psym-cwd-dep" "$w/home-psym-nd" "$w/home-psym-cd"

# native-olean-only & lsp-native-never-always: pure-C native fixtures (root + dependency package) prebuilt with stock `lake build`.
make_native_fixture() {
  local dir=$1
  rm -rf "$dir" && mkdir -p "$dir/c" "$dir/NatLib"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dir/lean-toolchain"
  cat > "$dir/c/add.c" <<'E'
#include <stdint.h>
uint32_t natlib_add(uint32_t a, uint32_t b) { return a + b + 10; }
E
  cat > "$dir/c/add2.c" <<'E'
#include <stdint.h>
uint32_t natlib_add(uint32_t a, uint32_t b) { return a + b + 30; }
E
  cat > "$dir/lakefile.lean" <<'E'
import Lake
open Lake DSL

package natproj

target add.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

target add2.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add2.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add2.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

lean_lib NatLib where
  precompileModules := true
  moreLinkObjs := #[add.o]

lean_lib NatUse where
  roots := #[`NatUse]

@[default_target]
lean_lib NatPure where
  roots := #[`NatPure]
E
  cat > "$dir/NatLib/Basic.lean" <<'E'
namespace NatLib
@[extern "natlib_add"]
opaque add (a b : UInt32) : UInt32
end NatLib
E
  cat > "$dir/NatLib.lean" <<'E'
import NatLib.Basic
E
  cat > "$dir/NatUse.lean" <<'E'
import NatLib
#eval NatLib.add 2 3
E
  cat > "$dir/NatPure.lean" <<'E'
#eval 42
E
  (cd "$dir" && "$TC/lake" build NatLib NatUse NatPure) > "$out/native-lake.log" 2>&1
}

make_dep_native_fixture() {
  local root=$1
  rm -rf "$root" && mkdir -p "$root/dep_nat/c" "$root/dep_nat/DepNat" "$root/app"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$root/dep_nat/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$root/app/lean-toolchain"
  cat > "$root/dep_nat/c/add.c" <<'E'
#include <stdint.h>
uint32_t depnat_add(uint32_t a, uint32_t b) { return a + b + 10; }
E
  cat > "$root/dep_nat/lakefile.lean" <<'E'
import Lake
open Lake DSL

package depnat

target add.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

@[default_target]
lean_lib DepNat where
  precompileModules := true
  moreLinkObjs := #[add.o]
E
  cat > "$root/dep_nat/DepNat/Basic.lean" <<'E'
namespace DepNat
@[extern "depnat_add"]
opaque add (a b : UInt32) : UInt32
end DepNat
E
  cat > "$root/dep_nat/DepNat.lean" <<'E'
import DepNat.Basic
E
  cat > "$root/app/lakefile.lean" <<E
import Lake
open Lake DSL

package appproj

require depnat from "$root/dep_nat"

@[default_target]
lean_lib App where
  roots := #[\`App]
E
  cat > "$root/app/App.lean" <<'E'
import DepNat
#eval DepNat.add 2 3
E
  (cd "$root/app" && "$TC/lake" update && "$TC/lake" build DepNat App) > "$out/native-dep-lake.log" 2>&1
}

make_materialized_native_fixture() {
  local dir=$1
  rm -rf "$dir" && mkdir -p "$dir/c" "$dir/NatMat"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dir/lean-toolchain"
  cat > "$dir/c/add.c" <<'E'
#include <stdint.h>
uint32_t natmat_add(uint32_t a, uint32_t b) { return a + b + 10; }
E
  cat > "$dir/lakefile.lean" <<'E'
import Lake
open Lake DSL

package natmatproj

target add.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

lean_lib NatMat where
  precompileModules := true
  moreLinkObjs := #[add.o]

lean_lib NatMid where
  roots := #[`NatMid]

@[default_target]
lean_lib NatTop where
  roots := #[`NatTop]
E
  cat > "$dir/NatMat/Basic.lean" <<'E'
import Lean
namespace NatMat
@[extern "natmat_add"]
opaque add (a b : UInt32) : UInt32
open Lean Elab Term in
elab "natmat_add% " a:num b:num : term => do
  let v := add a.getNat.toUInt32 b.getNat.toUInt32
  return mkRawNatLit v.toNat
end NatMat
E
  cat > "$dir/NatMat.lean" <<'E'
import NatMat.Basic
E
  cat > "$dir/NatMid.lean" <<'E'
import NatMat.Basic
def natMidVal : Nat := natmat_add% 2 3
E
  cat > "$dir/NatTop.lean" <<'E'
import NatMid
#eval natMidVal
E
  (cd "$dir" && "$TC/lake" build NatMat NatMid NatTop) > "$out/native-mat-lake.log" 2>&1
}

check_lsp_json() {
  python3 - "$@" <<'PY'
import json, sys
path, mode = sys.argv[1], sys.argv[2]
d = json.loads(open(path).read().splitlines()[-1])
assert d["done"] and not d["panicked"], f"incomplete/panicked: {d}"
if mode == "ok":
    expected = sys.argv[3]
    assert d["errors"] == 0 and d["infos"] == [expected], f"expected infos=[{expected!r}]: {d}"
elif mode == "missing-prim":
    forbidden = sys.argv[3:]
    err = d.get("firstError") or ""
    assert d["errors"] >= 1 and "missing primitive" in err, f"expected missing primitive error: {d}"
    for bad in forbidden:
        assert bad not in d["infos"], f"stale info {bad!r} in {d}"
elif mode == "reopen-ok":
    expected = sys.argv[3]
    assert not d["sawDepBuild"], f"unexpected dep build on reopen: {d}"
    assert d["errors"] == 0 and d["infos"] == [expected], f"expected reopen infos=[{expected!r}]: {d}"
elif mode == "stale-error":
    forbidden = sys.argv[3:]
    err = d.get("firstError") or ""
    assert d["errors"] >= 1 and ("out of date" in err or "missing primitive" in err), f"expected stale/missing error: {d}"
    for bad in forbidden:
        assert bad not in d["infos"], f"stale info {bad!r} in {d}"
elif mode == "reopen-missing-prim":
    forbidden = sys.argv[3:]
    err = d.get("firstError") or ""
    assert not d["sawDepBuild"], f"unexpected dep build on reopen: {d}"
    assert d["errors"] >= 1 and "missing primitive" in err, f"expected missing primitive error: {d}"
    for bad in forbidden:
        assert bad not in d["infos"], f"stale info {bad!r} in {d}"
else:
    raise ValueError(mode)
PY
}

check_state_clean() {
  python3 - "$1" <<'PY'
import pathlib, sys
state = pathlib.Path(sys.argv[1])
leaked = [p.name for p in state.iterdir()
          if ".tmp-" in p.name or p.name.startswith((
              "plan-run-", "meta-", "stock-modules-", "stock-oleans-", "build-", "natives-check-", "natives-list-", "natives-built", "natives-after-obs-", "build-old-"))]
assert not leaked, f"leaked temps: {leaked}"
for sub in ("natives-check", "stock-check"):
    nc = state / sub
    if nc.is_dir():
        entries = [p for p in nc.iterdir() if p.name != ".lock"]
        assert len(entries) <= 8, f"{sub} entries={len(entries)}"
        for p in entries:
            assert p.is_dir() and len(p.name) == 32 and all(c in "0123456789abcdef" for c in p.name), f"bad {sub} dir {p.name}"
PY
}

# Run the task-sharing fixture with its updates compiled by lean-native.
task_edits="$w/task-edits"
mkdir -p "$task_edits/CompPoly/Bivariate"
cp leap/lean-meta/lean-toolchain "$task_edits/"
cp leap/tests/fixtures/task_thunk_edits.lean "$task_edits/CompPoly/Bivariate/Bytes.lean"
cp leap/tests/fixtures/task_thunk_sharing.lean "$task_edits/CompPoly.lean"
cat > "$task_edits/lakefile.toml" <<'E'
name = "CompPoly"
[[lean_lib]]
name = "CompPoly"
precompileModules = true
E
if ! (cd "$task_edits" && "$TC/lake" build CompPoly) > "$out/task-edits-lake.log" 2>&1; then
  row native-task-edits 0 "stock build failed, see task-edits-lake.log"
elif ! LEAP_NATIVE_REPORT=1 build task-edits "$task_edits" --no-olean --offline CompPoly; then
  row native-task-edits 0 "leap build failed, see task-edits.log"
else
  cat "$task_edits"/.lake/leap/build/lanes/*.log >> "$out/task-edits.log"
  if grep -Fq 'CompPoly.Bivariate.Bytes (precompiled)' "$out/task-edits.log" &&
     grep -Eq 'ran from IR: .*delayedLength' "$out/task-edits.log" &&
     ! grep -Eq 'ran from IR: .*TaskThunkEdits\.edit' "$out/task-edits.log"; then
    row native-task-edits 1 "shared thunks after compiled array and structure updates"
  else
    row native-task-edits 0 "expected native edit and interpreted delayedLength, see task-edits.log"
  fi
fi
rm -rf "$task_edits" "$w/home-task-edits"

make_native_fixture "$w/native-base" || {
  row native-olean-only 0 "lake build of native fixture failed"
  row lsp-native-never-always 0 "lake build of native fixture failed"
}
if [ -f "$w/native-base/.lake/build/c/add.o" ]; then
  # native-olean-only:
  # 1) cold --olean-only never builds natives or writes natives*.json or panics;
  # 2) missing add.o under --olean-only does not rebuild or panic;
  # 3) normal build builds & links natives and evaluates C FFI (15);
  # 4) editing ONLY c/add.c (+10 -> +20) with .o/.so/Lean untouched: --olean-only does no native work & no stale 15;
  #    normal CLI rebuilds & invalidates module cache -> 25 (matching clean);
  # 5) swapping moreLinkObjs add.o -> add2.o (+30) with add.o still on disk & (package, library) unchanged:
  #    --olean-only does not build add2.o & no stale 25; normal CLI builds add2.o & invalidates cache -> 35;
  # 6) deleting add2.o: --olean-only rejects stale natives.json without rebuilding; normal rebuild restores 35;
  # 7) dependency package (dep_nat): editing ONLY dep_nat/c/add.c (+10 -> +20) invalidates --olean-only (no rebuild/stale 15)
  #    and normal CLI rebuilds dep_nat + dependency_set + App -> 25.
  cp -r "$w/native-base" "$w/nat-cli"
  nat_o="$w/nat-cli/.lake/build/c/add.o"
  nat_o2="$w/nat-cli/.lake/build/c/add2.o"
  st0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-cli build nat-olean-cold "$w/nat-cli" --no-ansi --olean-only NatLib NatUse NatPure; c1=$?
  st1=$(stat -c '%Y:%i' "$nat_o")
  no_nat1=0
  [ "$st0" = "$st1" ] && [ ! -e "$w/nat-cli/.lake/leap/natives.json" ] && [ ! -e "$w/nat-cli/.lake/leap/natives-built.json" ] \
    && ! grep -q "Building native libraries" "$out/nat-olean-cold.log" && ! grep -q "panicked at" "$out/nat-olean-cold.log" && no_nat1=1
  rm -f "$nat_o"
  HOME_NAME=nat-cli build nat-olean-missing "$w/nat-cli" --no-ansi --olean-only NatLib; c2=$?
  no_nat2=0
  [ ! -e "$nat_o" ] && [ ! -e "$w/nat-cli/.lake/leap/natives.json" ] && ! grep -q "panicked at" "$out/nat-olean-missing.log" && no_nat2=1
  HOME_NAME=nat-cli build nat-normal-after "$w/nat-cli" --no-ansi NatUse; c3=$?
  ok3=0
  [ -f "$nat_o" ] && [ -f "$w/nat-cli/.lake/leap/natives.json" ] && grep -q "info: NatUse.lean:.*15" "$out/nat-normal-after.log" && ok3=1

  # Edit ONLY c/add.c (+10 -> +20), leaving .o/.so and Lean files untouched.
  cat > "$w/nat-cli/c/add.c" <<'E'
#include <stdint.h>
uint32_t natlib_add(uint32_t a, uint32_t b) { return a + b + 20; }
E
  st_c0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-cli build nat-cedit-olean "$w/nat-cli" --no-ansi --olean-only NatUse; c4a=$?
  st_c1=$(stat -c '%Y:%i' "$nat_o")
  ok_cedit_o=0
  [ "$st_c0" = "$st_c1" ] && ! grep -q "info: NatUse.lean:.*15" "$out/nat-cedit-olean.log" \
    && ! grep -q "panicked at" "$out/nat-cedit-olean.log" && ok_cedit_o=1
  HOME_NAME=nat-cli build nat-cedit-norm "$w/nat-cli" --no-ansi NatUse; c4b=$?
  ok_cedit_n=0
  [ $c4b = 0 ] && grep -q "info: NatUse.lean:.*25" "$out/nat-cedit-norm.log" \
    && ! grep -q "info: NatUse.lean:.*15" "$out/nat-cedit-norm.log" && ok_cedit_n=1

  # Swap moreLinkObjs add.o -> add2.o (+30), leaving old add.o intact and (package, library) unchanged.
  sed -i 's/moreLinkObjs := #\[add.o\]/moreLinkObjs := #[add2.o]/' "$w/nat-cli/lakefile.lean"
  HOME_NAME=nat-cli build nat-swap-olean "$w/nat-cli" --no-ansi --olean-only NatUse; c5a=$?
  ok_swap_o=0
  [ ! -e "$nat_o2" ] && ! grep -q "info: NatUse.lean:.*25" "$out/nat-swap-olean.log" \
    && ! grep -q "panicked at" "$out/nat-swap-olean.log" && ok_swap_o=1
  HOME_NAME=nat-cli build nat-swap-norm "$w/nat-cli" --no-ansi NatUse; c5b=$?
  ok_swap_n=0
  [ $c5b = 0 ] && [ -f "$nat_o2" ] && grep -q "info: NatUse.lean:.*35" "$out/nat-swap-norm.log" \
    && ! grep -q "info: NatUse.lean:.*25" "$out/nat-swap-norm.log" && ok_swap_n=1

  # Delete add2.o -> stale rejection under --olean-only, then normal rebuild.
  rm -f "$nat_o2"
  HOME_NAME=nat-cli build nat-stale-olean "$w/nat-cli" --no-ansi --olean-only NatLib; c6a=$?
  ok_stale_o=0
  [ $c6a = 0 ] && [ ! -e "$nat_o2" ] && ! grep -q "panicked at" "$out/nat-stale-olean.log" && ok_stale_o=1
  HOME_NAME=nat-cli build nat-stale-rebuild "$w/nat-cli" --no-ansi NatUse; c6b=$?
  ok_stale_n=0
  [ $c6b = 0 ] && [ -f "$nat_o2" ] && grep -q "info: NatUse.lean:.*35" "$out/nat-stale-rebuild.log" && ok_stale_n=1
  clean_cli=0
  check_state_clean "$w/nat-cli/.lake/leap" && clean_cli=1

  # Dependency package with native C library.
  ok_dep_cli=0
  if make_dep_native_fixture "$w/nat-dep-cli"; then
    HOME_NAME=nat-cli build nat-dep-init "$w/nat-dep-cli/app" --no-ansi App; dc1=$?
    cat > "$w/nat-dep-cli/dep_nat/c/add.c" <<'E'
#include <stdint.h>
uint32_t depnat_add(uint32_t a, uint32_t b) { return a + b + 20; }
E
    dep_o="$w/nat-dep-cli/dep_nat/.lake/build/c/add.o"
    dst0=$(stat -c '%Y:%i' "$dep_o")
    HOME_NAME=nat-cli build nat-dep-olean "$w/nat-dep-cli/app" --no-ansi --olean-only App; dc2=$?
    dst1=$(stat -c '%Y:%i' "$dep_o")
    HOME_NAME=nat-cli build nat-dep-norm "$w/nat-dep-cli/app" --no-ansi App; dc3=$?
    [ $dc1 = 0 ] && grep -q "info: App.lean:.*15" "$out/nat-dep-init.log" \
      && [ "$dst0" = "$dst1" ] && ! grep -q "info: App.lean:.*15" "$out/nat-dep-olean.log" \
      && ! grep -q "panicked at" "$out/nat-dep-olean.log" \
      && [ $dc3 = 0 ] && grep -q "info: App.lean:.*25" "$out/nat-dep-norm.log" \
      && check_state_clean "$w/nat-dep-cli/app/.lake/leap" \
      && ok_dep_cli=1
  fi
  [ $c1 = 0 ] && [ $no_nat1 = 1 ] && [ $c2 = 0 ] && [ $no_nat2 = 1 ] && [ $c3 = 0 ] && [ $ok3 = 1 ] \
    && [ $ok_cedit_o = 1 ] && [ $ok_cedit_n = 1 ] && [ $ok_swap_o = 1 ] && [ $ok_swap_n = 1 ] \
    && [ $ok_stale_o = 1 ] && [ $ok_stale_n = 1 ] && [ $clean_cli = 1 ] && [ $ok_dep_cli = 1 ]
  row native-olean-only $(( $? == 0 )) "cold($c1,$no_nat1) miss($c2,$no_nat2) norm($c3,$ok3) cedit($ok_cedit_o,$ok_cedit_n) swap($ok_swap_o,$ok_swap_n) stale($ok_stale_o,$ok_stale_n) clean($clean_cli) dep($ok_dep_cli)"
  rm -rf "$w/nat-cli" "$w/nat-dep-cli" "$w/home-nat-cli"

  # lsp-native-never-always:
  # - LSP never converts without building natives or panicking, strictly produces missing-primitive error & no stale #eval;
  # - Reopen under never proves no child build/republication via sentinel file + status.jsonl inode + sawDepBuild==False;
  # - LSP always builds natives -> 15;
  # - Editing ONLY c/add.c (+10 -> +20): never does no native work & no stale 15, always -> 25;
  # - Swapping moreLinkObjs add.o -> add2.o (+30) with add.o intact: never does no native work & no stale 25, always -> 35;
  # - Deleting add2.o: stale never does no native work & no stale 35, stale always -> 35;
  # - Dependency package dep_nat: always -> 15, edit dep_nat/c/add.c (+10 -> +20) -> never (no native work, no stale 15) -> always -> 25.
  cp -r "$w/native-base" "$w/nat-lsp"
  nat_o="$w/nat-lsp/.lake/build/c/add.o"
  nat_o2="$w/nat-lsp/.lake/build/c/add2.o"
  st0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-lsp lsp_open nat-lsp-pure "$w/nat-lsp" never NatPure.lean; l1=$?
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-never "$w/nat-lsp" never NatUse.lean; l2=$?
  st1=$(stat -c '%Y:%i' "$nat_o")
  ino1=$(stat -c '%i' "$w/nat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
  touch "$w/nat-lsp/.lake/leap/build/.no-republish-sentinel"
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-never2 "$w/nat-lsp" never NatUse.lean; l3=$?
  ino2=$(stat -c '%i' "$w/nat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
  ok_never=0
  [ $l1 = 0 ] && [ $l2 = 0 ] && [ $l3 = 0 ] && [ "$st0" = "$st1" ] \
    && [ -f "$w/nat-lsp/.lake/leap/build/.no-republish-sentinel" ] && [ "$ino1" != "0" ] && [ "$ino1" = "$ino2" ] \
    && [ ! -e "$w/nat-lsp/.lake/leap/natives.json" ] && [ ! -e "$w/nat-lsp/.lake/leap/natives-built.json" ] \
    && check_lsp_json "$out/nat-lsp-pure.log" ok 42 2>/dev/null \
    && check_lsp_json "$out/nat-lsp-use-never.log" missing-prim 15 2>/dev/null \
    && check_lsp_json "$out/nat-lsp-use-never2.log" reopen-missing-prim 15 2>/dev/null \
    && ok_never=1
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-always "$w/nat-lsp" always NatUse.lean; l4=$?
  ok_always=0
  [ $l4 = 0 ] && [ -f "$w/nat-lsp/.lake/leap/natives.json" ] \
    && check_lsp_json "$out/nat-lsp-use-always.log" ok 15 2>/dev/null \
    && ok_always=1

  # Edit ONLY c/add.c (+10 -> +20) with .o/.so/Lean untouched.
  cat > "$w/nat-lsp/c/add.c" <<'E'
#include <stdint.h>
uint32_t natlib_add(uint32_t a, uint32_t b) { return a + b + 20; }
E
  lc_st0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-lsp lsp_open nat-lsp-cedit-never "$w/nat-lsp" never NatUse.lean; l5a=$?
  lc_st1=$(stat -c '%Y:%i' "$nat_o")
  ok_cedit_lsp=0
  HOME_NAME=nat-lsp lsp_open nat-lsp-cedit-always "$w/nat-lsp" always NatUse.lean; l5b=$?
  [ $l5a = 0 ] && [ "$lc_st0" = "$lc_st1" ] \
    && check_lsp_json "$out/nat-lsp-cedit-never.log" missing-prim 15 2>/dev/null \
    && [ $l5b = 0 ] && check_lsp_json "$out/nat-lsp-cedit-always.log" ok 25 2>/dev/null \
    && ok_cedit_lsp=1

  # Swap moreLinkObjs add.o -> add2.o (+30) with old add.o intact and (package, library) unchanged.
  sed -i 's/moreLinkObjs := #\[add.o\]/moreLinkObjs := #[add2.o]/' "$w/nat-lsp/lakefile.lean"
  HOME_NAME=nat-lsp lsp_open nat-lsp-swap-never "$w/nat-lsp" never NatUse.lean; l6a=$?
  ok_swap_never=0
  [ $l6a = 0 ] && [ ! -e "$nat_o2" ] && check_lsp_json "$out/nat-lsp-swap-never.log" stale-error 15 25 2>/dev/null && ok_swap_never=1
  HOME_NAME=nat-lsp lsp_open nat-lsp-swap-always "$w/nat-lsp" always NatUse.lean; l6b=$?
  ok_swap_always=0
  [ $l6b = 0 ] && [ -f "$nat_o2" ] && check_lsp_json "$out/nat-lsp-swap-always.log" ok 35 2>/dev/null && ok_swap_always=1

  # Delete add2.o -> stale never vs stale always.
  rm -f "$nat_o2"
  HOME_NAME=nat-lsp lsp_open nat-lsp-stale-never "$w/nat-lsp" never NatUse.lean; l7=$?
  ok_sn=0
  [ $l7 = 0 ] && [ ! -e "$nat_o2" ] && check_lsp_json "$out/nat-lsp-stale-never.log" missing-prim 15 25 35 2>/dev/null && ok_sn=1
  HOME_NAME=nat-lsp lsp_open nat-lsp-stale-always "$w/nat-lsp" always NatUse.lean; l8=$?
  ok_sa=0
  [ $l8 = 0 ] && [ -f "$nat_o2" ] && check_lsp_json "$out/nat-lsp-stale-always.log" ok 35 2>/dev/null && ok_sa=1
  clean_lsp=0
  check_state_clean "$w/nat-lsp/.lake/leap" && clean_lsp=1

  # Dependency package dep_nat in LSP (always -> 15, edit dep_nat/c/add.c -> never -> always -> 25).
  ok_dep_lsp=0
  if make_dep_native_fixture "$w/nat-dep-lsp"; then
    HOME_NAME=nat-lsp lsp_open nat-dep-lsp-always1 "$w/nat-dep-lsp/app" always App.lean; dl1=$?
    cat > "$w/nat-dep-lsp/dep_nat/c/add.c" <<'E'
#include <stdint.h>
uint32_t depnat_add(uint32_t a, uint32_t b) { return a + b + 20; }
E
    dep_o="$w/nat-dep-lsp/dep_nat/.lake/build/c/add.o"
    dst0=$(stat -c '%Y:%i' "$dep_o")
    HOME_NAME=nat-lsp lsp_open nat-dep-lsp-never "$w/nat-dep-lsp/app" never App.lean; dl2=$?
    dst1=$(stat -c '%Y:%i' "$dep_o")
    HOME_NAME=nat-lsp lsp_open nat-dep-lsp-always2 "$w/nat-dep-lsp/app" always App.lean; dl3=$?
    [ $dl1 = 0 ] && check_lsp_json "$out/nat-dep-lsp-always1.log" ok 15 2>/dev/null \
      && [ $dl2 = 0 ] && [ "$dst0" = "$dst1" ] && check_lsp_json "$out/nat-dep-lsp-never.log" missing-prim 15 2>/dev/null \
      && [ $dl3 = 0 ] && check_lsp_json "$out/nat-dep-lsp-always2.log" ok 25 2>/dev/null \
      && check_state_clean "$w/nat-dep-lsp/app/.lake/leap" \
      && ok_dep_lsp=1
  fi
  # Materialized native-derived Lean constant (`NatMid.natMidVal` computed via `NatMat.add` at elab time,
  # imported by `NatTop` which never calls `NatMat.add` directly):
  # Phase A: fresh stock stand-in under never (15, reopen skips child build) -> edit ONLY c/add.c (+10 -> +20)
  #          -> never refuses stale 15 without building natives -> always recovers 25.
  # Phase B: after always (25, warm .lake/leap/set + natives.json) -> edit ONLY c/add.c (+20 -> +30)
  #          -> never refuses stale 25 without building natives -> always recovers 35.
  ok_mat_lsp=0
  if make_materialized_native_fixture "$w/nat-mat-lsp"; then
    mat_o="$w/nat-mat-lsp/.lake/build/c/add.o"
    mst0=$(stat -c '%Y:%i' "$mat_o")
    HOME_NAME=nat-lsp lsp_open nat-mat-never1 "$w/nat-mat-lsp" never NatTop.lean; ml1=$?
    mst1=$(stat -c '%Y:%i' "$mat_o")
    mino1=$(stat -c '%i' "$w/nat-mat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
    touch "$w/nat-mat-lsp/.lake/leap/build/.no-republish-sentinel"
    HOME_NAME=nat-lsp lsp_open nat-mat-never2 "$w/nat-mat-lsp" never NatTop.lean; ml2=$?
    mino2=$(stat -c '%i' "$w/nat-mat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
    mat_reopen_ok=0
    [ -f "$w/nat-mat-lsp/.lake/leap/build/.no-republish-sentinel" ] && [ "$mino1" != "0" ] && [ "$mino1" = "$mino2" ] \
      && [ ! -e "$w/nat-mat-lsp/.lake/leap/natives.json" ] && mat_reopen_ok=1

    cat > "$w/nat-mat-lsp/c/add.c" <<'E'
#include <stdint.h>
uint32_t natmat_add(uint32_t a, uint32_t b) { return a + b + 20; }
E
    mst2=$(stat -c '%Y:%i' "$mat_o")
    HOME_NAME=nat-lsp lsp_open nat-mat-cedit1-never "$w/nat-mat-lsp" never NatTop.lean; ml3=$?
    mst3=$(stat -c '%Y:%i' "$mat_o")
    HOME_NAME=nat-lsp lsp_open nat-mat-cedit1-always "$w/nat-mat-lsp" always NatTop.lean; ml4=$?

    cat > "$w/nat-mat-lsp/c/add.c" <<'E'
#include <stdint.h>
uint32_t natmat_add(uint32_t a, uint32_t b) { return a + b + 30; }
E
    mst4=$(stat -c '%Y:%i' "$mat_o")
    HOME_NAME=nat-lsp lsp_open nat-mat-cedit2-never "$w/nat-mat-lsp" never NatTop.lean; ml5=$?
    mst5=$(stat -c '%Y:%i' "$mat_o")
    HOME_NAME=nat-lsp lsp_open nat-mat-cedit2-always "$w/nat-mat-lsp" always NatTop.lean; ml6=$?

    [ $ml1 = 0 ] && [ $ml2 = 0 ] && [ "$mst0" = "$mst1" ] && [ "$mat_reopen_ok" = 1 ] \
      && check_lsp_json "$out/nat-mat-never1.log" ok 15 2>/dev/null \
      && check_lsp_json "$out/nat-mat-never2.log" reopen-ok 15 2>/dev/null \
      && [ $ml3 = 0 ] && [ "$mst2" = "$mst3" ] && check_lsp_json "$out/nat-mat-cedit1-never.log" stale-error 15 2>/dev/null \
      && [ $ml4 = 0 ] && check_lsp_json "$out/nat-mat-cedit1-always.log" ok 25 2>/dev/null \
      && [ $ml5 = 0 ] && [ "$mst4" = "$mst5" ] && check_lsp_json "$out/nat-mat-cedit2-never.log" stale-error 15 25 2>/dev/null \
      && [ $ml6 = 0 ] && check_lsp_json "$out/nat-mat-cedit2-always.log" ok 35 2>/dev/null \
      && check_state_clean "$w/nat-mat-lsp/.lake/leap" \
      && ok_mat_lsp=1
  fi
  [ $ok_never = 1 ] && [ $ok_always = 1 ] && [ $ok_cedit_lsp = 1 ] && [ $ok_swap_never = 1 ] \
    && [ $ok_swap_always = 1 ] && [ $ok_sn = 1 ] && [ $ok_sa = 1 ] && [ $clean_lsp = 1 ] && [ $ok_dep_lsp = 1 ] && [ $ok_mat_lsp = 1 ]
  row lsp-native-never-always $(( $? == 0 )) "never($ok_never) always($ok_always) cedit($ok_cedit_lsp) swap($ok_swap_never,$ok_swap_always) stale($ok_sn,$ok_sa) clean($clean_lsp) dep($ok_dep_lsp) mat($ok_mat_lsp)"
  rm -rf "$w/nat-lsp" "$w/nat-dep-lsp" "$w/nat-mat-lsp" "$w/home-nat-lsp"
fi
rm -rf "$w/native-base"

# concurrent-plans:
# Wave 1: concurrent CLI (normal, --no-olean, --olean-only, same-key, >KEEP distinct targets) + LSP (never, always)
#         on one workspace without clobbering plan flags, panicking on eviction/refresh, or leaking temps.
# Wave 2: concurrent ACTUAL module replacement (repeatedly editing & rebuilding Mod.Shared into .lake/leap/set)
#         while concurrent CLI builds and LSP sessions read Mod.User importing Mod.Shared without ENOENT or panics.
mkdir -p "$w/conc/Mod"
printf '%s\n' "$LEAN_TOOLCHAIN" > "$w/conc/lean-toolchain"
{
  echo 'import Lake'
  echo 'open Lake DSL'
  echo 'package concproj'
  echo '@[default_target]'
  echo 'lean_lib Mod.M0 where'
  echo '  roots := #[`Mod.M0]'
  for i in $(seq 1 10); do
    echo "lean_lib Mod.M$i where"
    echo "  roots := #[\`Mod.M$i]"
  done
  echo 'lean_lib Mod.Shared where'
  echo '  roots := #[`Mod.Shared]'
  echo 'lean_lib Mod.User where'
  echo '  roots := #[`Mod.User]'
} > "$w/conc/lakefile.lean"
for i in $(seq 0 10); do
  printf 'def m%d : Nat := %d\n#eval m%d\n' "$i" "$i" "$i" > "$w/conc/Mod/M$i.lean"
done
printf 'def sharedVal : Nat := 100\n' > "$w/conc/Mod/Shared.lean"
printf 'import Mod.Shared\n#eval sharedVal\n' > "$w/conc/Mod/User.lean"
if (cd "$w/conc" && "$TC/lake" build Mod.M0 Mod.M1 Mod.M2 Mod.M3 Mod.M4 Mod.M5 Mod.M6 Mod.M7 Mod.M8 Mod.M9 Mod.M10 Mod.Shared Mod.User) > "$out/conc-lake.log" 2>&1; then
  # Warm resolver and lsp-server once so all concurrent processes race directly on plan_cache, build, and set.
  HOME_NAME=conc build conc-warm "$w/conc" --no-ansi --olean-only Mod.M0 >/dev/null 2>&1 || true
  HOME_NAME=conc lsp_open conc-warm-lsp "$w/conc" never Mod/M0.lean >/dev/null 2>&1 || true
  rm -rf "$w/conc/.lake/leap"
  conc_pids=()
  for i in 1 2 3 4 5; do
    HOME_NAME=conc build "conc-norm-$i" "$w/conc" --no-ansi "Mod.M$i" &
    conc_pids+=($!)
  done
  for i in 6 7; do
    HOME_NAME=conc build "conc-noolean-$i" "$w/conc" --no-ansi --no-olean "Mod.M$i" &
    conc_pids+=($!)
  done
  for i in 8 9; do
    HOME_NAME=conc build "conc-oleanonly-$i" "$w/conc" --no-ansi --olean-only "Mod.M$i" &
    conc_pids+=($!)
  done
  HOME_NAME=conc build conc-same-norm "$w/conc" --no-ansi Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc build conc-same-noolean "$w/conc" --no-ansi --no-olean Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc build conc-same-oleanonly "$w/conc" --no-ansi --olean-only Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc lsp_open conc-lsp-never "$w/conc" never Mod/M0.lean & conc_pids+=($!)
  HOME_NAME=conc lsp_open conc-lsp-always "$w/conc" always Mod/M1.lean & conc_pids+=($!)
  conc_fail=0
  for pid in "${conc_pids[@]}"; do
    wait "$pid" || conc_fail=$((conc_fail + 1))
  done

  # Wave 2: seed Mod.Shared + Mod.User, then race writer replacing Mod.Shared's artifact in .lake/leap/set
  # against concurrent CLI builds of Mod.User and concurrent LSP sessions reading Mod.User.
  HOME_NAME=conc build conc-repl-seed "$w/conc" --no-ansi Mod.User || conc_fail=$((conc_fail + 1))
  repl_pids=()
  (
    for v in 101 102 103 104 105; do
      printf 'def sharedVal : Nat := %d\n' "$v" > "$w/conc/Mod/Shared.lean.tmp"
      mv "$w/conc/Mod/Shared.lean.tmp" "$w/conc/Mod/Shared.lean"
      HOME_NAME=conc build "conc-repl-writer-$v" "$w/conc" --no-ansi --no-olean Mod.Shared || exit 1
    done
  ) & repl_pids+=($!)
  for r in 1 2 3 4; do
    HOME_NAME=conc build "conc-repl-cli-$r" "$w/conc" --no-ansi --no-olean Mod.User & repl_pids+=($!)
    HOME_NAME=conc lsp_open "conc-repl-lsp-$r" "$w/conc" never Mod/User.lean & repl_pids+=($!)
  done
  repl_fail=0
  for pid in "${repl_pids[@]}"; do
    wait "$pid" || repl_fail=$((repl_fail + 1))
  done
  HOME_NAME=conc lsp_open conc-repl-lsp-final "$w/conc" never Mod/User.lean || repl_fail=$((repl_fail + 1))

  conc_check=$(python3 - "$out" "$w/conc/.lake/leap" <<'PY' 2>&1
import json, pathlib, sys
out, state = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
for p in sorted(out.glob("conc-*.log")):
    txt = p.read_text(errors="replace")
    assert "panicked at" not in txt, f"panic in {p.name}"
    assert "No such file or directory" not in txt, f"ENOENT in {p.name}: {txt[-400:]}"
for name in ("conc-noolean-6.log", "conc-noolean-7.log", "conc-same-noolean.log"):
    txt = (out / name).read_text(errors="replace")
    assert "from stock .olean" not in txt, f"--no-olean used stock olean in {name}"
for name, expected in (("conc-lsp-never.log", ["0"]), ("conc-lsp-always.log", ["1"])):
    d = json.loads((out / name).read_text().splitlines()[-1])
    assert d["done"] and not d["panicked"] and d["errors"] == 0 and d["infos"] == expected, f"{name}: {d}"
valid_vals = {str(v) for v in range(100, 106)}
for r in range(1, 5):
    name = f"conc-repl-lsp-{r}.log"
    d = json.loads((out / name).read_text().splitlines()[-1])
    assert d["done"] and not d["panicked"], f"{name}: {d}"
    if d["errors"] == 0:
        assert len(d["infos"]) == 1 and d["infos"][0] in valid_vals, f"{name} unexpected infos: {d}"
    else:
        err = d.get("firstError") or ""
        assert d["errors"] == 1 and ("the dependency set changed while the file opened" in err or "Dependencies are out of date" in err), f"{name} unexpected error: {d}"
dfinal = json.loads((out / "conc-repl-lsp-final.log").read_text().splitlines()[-1])
assert dfinal["done"] and not dfinal["panicked"] and dfinal["errors"] == 0 and dfinal["infos"] == ["105"], f"final: {dfinal}"
plans = state / "plans"
entries = [p for p in plans.iterdir() if p.name != ".lock"]
assert 1 <= len(entries) <= 8, f"plan_cache entries={len(entries)}"
for p in entries:
    assert p.is_dir() and len(p.name) == 32 and all(c in "0123456789abcdef" for c in p.name), f"bad plan dir {p.name}"
    for f in ("plan.json", "observed.json", "snapshot.json"):
        json.loads((p / f).read_text())
leaked = [p.name for p in state.iterdir()
          if ".tmp-" in p.name or p.name.startswith((
              "plan-run-", "meta-", "stock-modules-", "stock-oleans-", "build-", "natives-check-", "natives-list-", "natives-built", "natives-after-obs-", "build-old-"))]
assert not leaked, f"leaked temps: {leaked}"
print(f"ok ({len(entries)} plan entries, wave2 replacement ok, 0 leaks)")
PY
  ); conc_py=$?
  [ "$conc_fail" = 0 ] && [ "$repl_fail" = 0 ] && [ "$conc_py" = 0 ]
  row concurrent-plans $(( $? == 0 )) "wave1 failed $conc_fail of ${#conc_pids[@]}; wave2 failed $repl_fail of ${#repl_pids[@]}; $conc_check"
else
  row concurrent-plans 0 "lake build of conc fixture failed"
fi
rm -rf "$w/conc" "$w/home-conc"

# lake-lean-args: Lake `moreLeanArgs` / `weakLeanArgs` `-D` parity across `leap build`, `leap lean`, and `leap serve`
# (per-package/library/exe scope, precedence, setup and source overrides, dependency isolation, warm option-change
# cache invalidation including 20k heartbeats, and malformed/unknown/cross-module option diagnostics).
mkdir -p "$w/la-dep" "$w/la-ws/Exe" "$w/la-weak" "$w/la-hb" "$w/la-diag" "$w/la-scratch" "$w/la-standalone"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-dep/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-ws/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-weak/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-hb/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-diag/lean-toolchain"
cp "$repo/leap/lean-meta/lean-toolchain" "$w/la-scratch/lean-toolchain"

# 1. Multi-package/library/exe precedence, setup/source overrides, library-registered option, and dependency isolation.
cat > "$w/la-dep/lakefile.toml" <<'TOML'
name = "la_dep"
moreLeanArgs = ["-DmaxHeartbeats=88888"]
[[lean_lib]]
name = "LaDep"
TOML
cat > "$w/la-dep/LaDep.lean" <<'LEAN'
import Lean
register_option laDep.flag : Bool := { defValue := false, descr := "dep flag" }
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println s!"LADEP_HB={maxHeartbeats.get (← getOptions)}"
LEAN

cat > "$w/la-ws/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package la_ws where
  weakLeanArgs := #["-DmaxHeartbeats=11111", "-Dweak.laUnknown=true", "-j1"]
  moreLeanArgs := #["-DmaxHeartbeats=22222"]
  moreGlobalServerArgs := #["-DmaxHeartbeats=15000"]
  moreServerOptions := #[⟨`pp.explicit, true⟩]

require la_dep from "../la-dep"

lean_lib LibA
lean_lib LibB where
  weakLeanArgs := #["-DmaxHeartbeats=33333"]
lean_lib LibC where
  moreLeanArgs := #["-D", "maxHeartbeats=44444", "-DlaDep.flag=true"]
lean_lib LibD where
  moreLeanArgs := #["-DmaxHeartbeats=44444"]
  leanOptions := #[⟨`maxHeartbeats, 55555⟩]
lean_lib LibW1 where
  moreLeanArgs := #["-Dweak.maxHeartbeats=20000"]
  leanOptions := #[⟨`maxHeartbeats, 40000⟩]
lean_lib LibW2 where
  moreLeanArgs := #["-DmaxHeartbeats=20000"]
  leanOptions := #[⟨`weak.maxHeartbeats, 40000⟩]
lean_lib LibSrc where
  moreLeanArgs := #["-DmaxHeartbeats=20000"]
lean_lib LibNoImport where
  moreLeanArgs := #["-DlaDep.flag=true"]
lean_exe laexe where
  root := `Exe.Main
  moreLeanArgs := #["-DmaxHeartbeats=66666"]
LEAN

la_mkmod() {
  cat > "$1" <<LEAN
import Lean
$3
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let o ← getOptions
  IO.println s!"$2_HB={maxHeartbeats.get o} EXP={pp.explicit.get o} $4"
LEAN
}
la_mkmod "$w/la-ws/LibA.lean" "LIBA" "import LaDep" ""
la_mkmod "$w/la-ws/LibB.lean" "LIBB" "" ""
la_mkmod "$w/la-ws/LibC.lean" "LIBC" "import LaDep" 'DEPFLAG={laDep.flag.get o}'
la_mkmod "$w/la-ws/LibD.lean" "LIBD" "" ""
la_mkmod "$w/la-ws/LibW1.lean" "LIBW1" "" ""
la_mkmod "$w/la-ws/LibW2.lean" "LIBW2" "" ""
la_mkmod "$w/la-ws/LibNoImport.lean" "LIBNOIMP" "" ""
cat > "$w/la-ws/LibSrc.lean" <<'LEAN'
import Lean
open Lean Elab Command in
set_option maxHeartbeats 77777 in
#eval show CommandElabM Unit from do
  IO.println s!"LIBSRC_IN={maxHeartbeats.get (← getOptions)}"
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println s!"LIBSRC_OUT={maxHeartbeats.get (← getOptions)}"
LEAN
cat > "$w/la-ws/Exe/Main.lean" <<'LEAN'
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println s!"EXE_HB={maxHeartbeats.get (← getOptions)}"
def main : IO Unit := pure ()
LEAN

HOME_NAME=la-ws build la-build-1 "$w/la-ws" --no-olean LibA LibB LibC LibD LibW1 LibW2 LibSrc Exe.Main; c_la_b1=$?
# LibNoImport uses `-DlaDep.flag=true` without importing `LaDep`: must fail (no cross-module option leakage).
HOME_NAME=la-ws build la-noimp "$w/la-ws" --no-olean LibNoImport; c_la_noimp=$?

# `leap lean` on declared modules: applies `moreLeanArgs`, `leanOptions` overrides `moreLeanArgs`.
la_run_lean() {
  local name=$1 dir=$2 file=$3 home=$w/home-${HOME_NAME:-$1}; shift 3
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  (cd "$dir" && HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" lean "$@"' "$BIN" "$file" "$@") > "$out/$name.log" 2>&1
}
HOME_NAME=la-ws la_run_lean la-lean-c "$w/la-ws" LibC.lean; c_la_lc=$?
HOME_NAME=la-ws la_run_lean la-lean-d "$w/la-ws" LibD.lean; c_la_ld=$?
HOME_NAME=la-ws la_run_lean la-lean-c-cli "$w/la-ws" LibC.lean -- -DmaxHeartbeats=99999; c_la_lcc=$?
HOME_NAME=la-ws la_run_lean la-lean-d-cli "$w/la-ws" LibD.lean -- -DmaxHeartbeats=99999; c_la_ldc=$?

# Warm dependency `moreLeanArgs` change: 88888 -> 77777 must invalidate dependency-set + UserCache and rebuild LaDep.
cat > "$w/la-dep/lakefile.toml" <<'TOML'
name = "la_dep"
moreLeanArgs = ["-DmaxHeartbeats=77777"]
[[lean_lib]]
name = "LaDep"
TOML
HOME_NAME=la-ws build la-dep-warm "$w/la-ws" --no-olean LibA; c_la_depw=$?

# Editor (`leap serve`) on LibC & LibD: uses `serverOptions` + `moreGlobalServerArgs`, NOT `moreLeanArgs`/`weakLeanArgs`.
# Then mutate `la-dep/lakefile.toml` (77777 -> 66666) and verify LSP `never` detects stale dep while `always` rebuilds it.
la_lsp_probe() {
  local log=$1 wsdir=$2 file=$3 mode=$4 home=$5
  HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    python3 - "$BIN" "$wsdir" "$file" "$mode" > "$log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time
bin_path, ws_dir, target_rel, dep_mode = sys.argv[1], pathlib.Path(sys.argv[2]), sys.argv[3], sys.argv[4]
target = ws_dir / target_rel
uri = "file://" + str(target)
text = target.read_text()
proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
)
def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()
rx = bytearray()
def recv(deadline):
    while True:
        sep = rx.find(b"\r\n\r\n")
        if sep != -1:
            hdrs = {}
            for line in rx[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                hdrs[k.strip().lower()] = v.strip()
            n = int(hdrs.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx) >= end:
                body = bytes(rx[sep + 4:end]); del rx[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk: return None
        rx.extend(chunk)
send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": "file://" + str(ws_dir), "capabilities": {}}})
deadline = time.time() + 90
while (m := recv(deadline)) is not None:
    if m.get("id") == 1: break
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
    "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text},
    "dependencyBuildMode": dep_mode,
}})
diags, saw_progress, saw_empty, done = [], False, False, False
while time.time() < deadline:
    m = recv(deadline)
    if m is None: break
    method = m.get("method")
    if method == "textDocument/publishDiagnostics" and m["params"].get("uri") == uri:
        diags = m["params"].get("diagnostics", [])
        if saw_empty:
            done = True; break
    elif method == "$/lean/fileProgress" and m["params"].get("textDocument", {}).get("uri") == uri:
        pl = m["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in pl):
            saw_progress = True; saw_empty = False
        else:
            saw_empty = True
            if saw_progress or diags or any(p.get("kind") == 2 for p in pl):
                done = True; break
send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try: proc.wait(timeout=10)
except subprocess.TimeoutExpired: proc.kill()
print(json.dumps({"done": done, "messages": [d.get("message", "") for d in diags], "errors": [d.get("message", "") for d in diags if d.get("severity", 1) == 1]}))
sys.exit(0 if done else 1)
PY
}
la_lsp_probe "$out/la-lsp-c.log" "$w/la-ws" LibC.lean always "$w/home-la-ws"; c_la_lspc=$?
la_lsp_probe "$out/la-lsp-d.log" "$w/la-ws" LibD.lean always "$w/home-la-ws"; c_la_lspd=$?
cat > "$w/la-dep/lakefile.toml" <<'TOML'
name = "la_dep"
moreLeanArgs = ["-DmaxHeartbeats=66666"]
[[lean_lib]]
name = "LaDep"
TOML
la_lsp_probe "$out/la-lsp-never.log" "$w/la-ws" LibA.lean never "$w/home-la-ws"; c_la_lspn=$?
la_lsp_probe "$out/la-lsp-always.log" "$w/la-ws" LibA.lean always "$w/home-la-ws"; c_la_lspa=$?

# 2. Weak-only workspace: `leap build` uses `pkg.weakLeanArgs ++ lib.weakLeanArgs` (33333),
# while `leap lean` omits `weakLeanArgs` (200000) without polluting `leap build`'s cache or `.lake/leap/set`.
cat > "$w/la-weak/lakefile.toml" <<'TOML'
name = "la_weak"
weakLeanArgs = ["-DmaxHeartbeats=11111"]
[[lean_lib]]
name = "WLib"
weakLeanArgs = ["-DmaxHeartbeats=33333"]
TOML
la_mkmod "$w/la-weak/WLib.lean" "WONLY" "" ""
HOME_NAME=la-weak build la-weak-b1 "$w/la-weak" --no-olean WLib; c_la_wb1=$?
HOME_NAME=la-weak la_run_lean la-weak-lean "$w/la-weak" WLib.lean; c_la_wl=$?
HOME_NAME=la-weak build la-weak-b2 "$w/la-weak" --no-olean WLib; c_la_wb2=$?

# 3. Real 20k heartbeat enforcement + warm cache invalidation on `moreLeanArgs` and `weakLeanArgs` changes.
cat > "$w/la-hb/Hb.lean" <<'LEAN'
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println s!"HB_OPT={maxHeartbeats.get (← getOptions)}"
open Lean Elab Command in
run_cmd liftCoreM do
  let mut acc : Nat := 0
  for i in [:60000] do
    let xs := List.range (1000 + i % 2)
    acc := acc + xs.length
    Core.checkSystem "la_hb_test"
LEAN
la_write_hb_toml() {
  cat > "$w/la-hb/lakefile.toml" <<TOML
name = "la_hb"
[[lean_lib]]
name = "Hb"
$1
TOML
}
la_write_hb_toml 'moreLeanArgs = ["-DmaxHeartbeats=200000"]'
HOME_NAME=la-hb build la-hb-more-200 "$w/la-hb" --no-olean Hb; c_la_hm200=$?
HOME_NAME=la-hb build la-hb-more-200-warm "$w/la-hb" --no-olean Hb; c_la_hm200w=$?
la_write_hb_toml 'moreLeanArgs = ["-DmaxHeartbeats=20000"]'
HOME_NAME=la-hb build la-hb-more-20 "$w/la-hb" --no-olean Hb; c_la_hm20=$?
la_write_hb_toml 'weakLeanArgs = ["-DmaxHeartbeats=20000"]'
HOME_NAME=la-hb build la-hb-weak-20 "$w/la-hb" --no-olean Hb; c_la_hw20=$?
la_write_hb_toml 'weakLeanArgs = ["-DmaxHeartbeats=200000"]'
HOME_NAME=la-hb build la-hb-weak-200 "$w/la-hb" --no-olean Hb; c_la_hw200=$?
la_write_hb_toml 'weakLeanArgs = ["-DmaxHeartbeats=20000"]'
HOME_NAME=la-hb build la-hb-weak-20-again "$w/la-hb" --no-olean Hb; c_la_hw20b=$?

# 4. Diagnostics on malformed/invalid `-D` in `moreLeanArgs`, with unused bad libs not breaking unrelated targets.
cat > "$w/la-diag/lakefile.toml" <<'TOML'
name = "la_diag"
[[lean_lib]]
name = "GoodLib"
[[lean_lib]]
name = "OkWeakUnknown"
moreLeanArgs = ["-Dweak.nonExistentOpt=true", "-R", "-DignoredByR=1"]
[[lean_lib]]
name = "BadNoEq"
moreLeanArgs = ["-Dfoo"]
[[lean_lib]]
name = "BadTrailing"
moreLeanArgs = ["-D"]
[[lean_lib]]
name = "BadTypeShadowed"
moreLeanArgs = ["-DmaxHeartbeats=notanat"]
leanOptions = { maxHeartbeats = 40000 }
[[lean_lib]]
name = "BadUnknown"
moreLeanArgs = ["-DunknownOpt=true"]
[[lean_lib]]
name = "BadWeakType"
moreLeanArgs = ["-Dweak.maxHeartbeats=notanat"]
TOML
for m in GoodLib OkWeakUnknown BadNoEq BadTrailing BadTypeShadowed BadUnknown BadWeakType; do
  printf 'def x_%s : Nat := 1\n' "$m" > "$w/la-diag/$m.lean"
done
HOME_NAME=la-diag build la-diag-good "$w/la-diag" --no-olean GoodLib OkWeakUnknown; c_la_dg=$?
HOME_NAME=la-diag build la-diag-noeq "$w/la-diag" --no-olean BadNoEq; c_la_dne=$?
HOME_NAME=la-diag build la-diag-trail "$w/la-diag" --no-olean BadTrailing; c_la_dtr=$?
HOME_NAME=la-diag build la-diag-type "$w/la-diag" --no-olean BadTypeShadowed; c_la_dty=$?
HOME_NAME=la-diag build la-diag-unk "$w/la-diag" --no-olean BadUnknown; c_la_duk=$?
HOME_NAME=la-diag build la-diag-wtype "$w/la-diag" --no-olean BadWeakType; c_la_dwt=$?

# 5. Workspace scratch files outside declared libs (`leap lean`, with and without workspace imports):
# must carry `root.leanOptions` + `root.moreLeanArgs` (excluding `weakLeanArgs`, `moreServerOptions`, and
# `moreGlobalServerArgs`), honor CLI `-D` override precedence (`root.moreLeanArgs < CLI -D < root.leanOptions`),
# enforce a root 20k heartbeat budget, pick up warm `lakefile.toml` edits, and preserve true standalone behavior.
cat > "$w/la-scratch/lakefile.toml" <<'TOML'
name = "la_scratch"
defaultTargets = ["SDep"]
moreLeanArgs = ["-DmaxHeartbeats=33333", "-Dpp.all=true"]
weakLeanArgs = ["-DmaxHeartbeats=44444", "-Dpp.explicit=true"]
moreServerOptions = { pp.universes = true }
moreGlobalServerArgs = ["-Dpp.notation=false"]

[leanOptions]
pp.proofs = true

[[lean_lib]]
name = "SDep"
moreLeanArgs = ["-DmaxHeartbeats=77777"]
TOML
cat > "$w/la-scratch/SDep.lean" <<'LEAN'
def sDepVal : Nat := 42
LEAN
cat > "$w/la-scratch/ScratchNoImp.lean" <<'LEAN'
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let o ← getOptions
  IO.println s!"SCR_NOIMP hb={maxHeartbeats.get o} ppAll={pp.all.get o} ppExp={pp.explicit.get o} ppProofs={pp.proofs.get o} ppUniv={pp.universes.get o} ppNot={pp.notation.get o}"
LEAN
cat > "$w/la-scratch/ScratchWithImp.lean" <<'LEAN'
import Lean
import SDep
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let o ← getOptions
  IO.println s!"SCR_WITHIMP dep={sDepVal} hb={maxHeartbeats.get o} ppAll={pp.all.get o} ppExp={pp.explicit.get o} ppProofs={pp.proofs.get o} ppUniv={pp.universes.get o} ppNot={pp.notation.get o}"
LEAN
cat > "$w/la-scratch/ScratchHbNoImp.lean" <<'LEAN'
import Lean
open Lean Elab Command in
run_cmd liftCoreM do
  let mut acc : Nat := 0
  for i in [:60000] do
    let xs := List.range (1000 + i % 2)
    acc := acc + xs.length
    Core.checkSystem "scr_hb_noimp"
LEAN
cat > "$w/la-scratch/ScratchHbWithImp.lean" <<'LEAN'
import Lean
import SDep
open Lean Elab Command in
run_cmd liftCoreM do
  let mut acc : Nat := sDepVal
  for i in [:60000] do
    let xs := List.range (1000 + i % 2)
    acc := acc + xs.length
    Core.checkSystem "scr_hb_withimp"
LEAN
cat > "$w/la-standalone/PureStandalone.lean" <<'LEAN'
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let o ← getOptions
  IO.println s!"PURE_STANDALONE hb={maxHeartbeats.get o} ppAll={pp.all.get o} ppProofs={pp.proofs.get o}"
LEAN

# Cold scratch without workspace import (exercises `--no-targets`), then with CLI `-D` override.
HOME_NAME=la-scratch la_run_lean la-scr-noimp-1 "$w/la-scratch" ScratchNoImp.lean; c_la_sni1=$?
HOME_NAME=la-scratch la_run_lean la-scr-noimp-cli "$w/la-scratch" ScratchNoImp.lean -- -DmaxHeartbeats=88888 -Dpp.proofs=false; c_la_snic=$?
# Cold scratch WITH workspace import (synthetic-module path), then with CLI `-D` override.
HOME_NAME=la-scratch la_run_lean la-scr-wimp-1 "$w/la-scratch" ScratchWithImp.lean; c_la_swi1=$?
HOME_NAME=la-scratch la_run_lean la-scr-wimp-cli "$w/la-scratch" ScratchWithImp.lean -- -DmaxHeartbeats=99999 -Dpp.proofs=false; c_la_swic=$?
# Warm `lakefile.toml` edit: root 20k budget in `[leanOptions]` + changed `moreLeanArgs` must take effect on BOTH paths.
cat > "$w/la-scratch/lakefile.toml" <<'TOML'
name = "la_scratch"
defaultTargets = ["SDep"]
moreLeanArgs = ["-Dpp.all=false"]
weakLeanArgs = ["-DmaxHeartbeats=44444", "-Dpp.explicit=true"]
moreServerOptions = { pp.universes = true }
moreGlobalServerArgs = ["-Dpp.notation=false"]

[leanOptions]
maxHeartbeats = 20000
pp.proofs = false

[[lean_lib]]
name = "SDep"
moreLeanArgs = ["-DmaxHeartbeats=77777"]
TOML
HOME_NAME=la-scratch la_run_lean la-scr-noimp-warm "$w/la-scratch" ScratchNoImp.lean; c_la_sniw=$?
HOME_NAME=la-scratch la_run_lean la-scr-wimp-warm "$w/la-scratch" ScratchWithImp.lean; c_la_swiw=$?
HOME_NAME=la-scratch la_run_lean la-scr-hb-noimp "$w/la-scratch" ScratchHbNoImp.lean; c_la_shni=$?
HOME_NAME=la-scratch la_run_lean la-scr-hb-wimp "$w/la-scratch" ScratchHbWithImp.lean; c_la_shwi=$?
# An incomplete import in a scratch file gets Lake's scanner error or Lean's parser error.
mkdir -p "$w/la-scratch/sub"
printf 'import' > "$w/la-scratch/sub/BadImport.lean"
HOME_NAME=la-scratch la_run_lean la-bad-import "$w/la-scratch" ./sub/BadImport.lean; lake_error=$?
(cd "$w/la-scratch" && HOME="$w/home-la-scratch" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
  bash -c 'exec -a leap "$0" env lean ./sub/BadImport.lean' "$BIN") > "$out/la-raw-import.log" 2>&1; raw_error=$?
# The scanner can finish before an invalid import. The full header parser
# reports the tab and stops before the first command.
printf 'import\tInit\n#check List\n' > "$w/la-scratch/sub/BadTab.lean"
HOME_NAME=la-scratch la_run_lean la-bad-tab "$w/la-scratch" ./sub/BadTab.lean; tab_error=$?
# After a valid header the parser recovers a command token. Report both
# errors, then elaborate the next command.
printf 'import Lean\nimport\tStd\n#check List\n' > "$w/la-scratch/sub/LateImport.lean"
HOME_NAME=la-scratch la_run_lean la-late-import "$w/la-scratch" ./sub/LateImport.lean; late_error=$?
if [ "$lake_error" = 1 ] && [ "$raw_error" = 1 ] && [ "$tab_error" = 1 ] && [ "$late_error" = 1 ] &&
   grep -Fxq 'error: ./sub/BadImport.lean:1:6: unexpected end of input' "$out/la-bad-import.log" &&
   grep -Fxq './sub/BadImport.lean:1:6: error: unexpected end of input; expected identifier' "$out/la-raw-import.log" &&
   grep -Fq 'BadTab.lean:1:6: tabs are not allowed; please configure your editor to expand them' "$out/la-bad-tab.log" &&
   ! grep -Fq 'List.{' "$out/la-bad-tab.log" &&
   grep -Fq 'LateImport.lean:2:6: tabs are not allowed' "$out/la-late-import.log" &&
   grep -Fq 'LateImport.lean:2:0: unexpected command' "$out/la-late-import.log" &&
   grep -Fq 'LateImport.lean:3:0: List.{' "$out/la-late-import.log"; then
  row scratch-import 1 "Lake and raw Lean diagnostics"
else
  row scratch-import 0 "Lake exit $lake_error, raw exit $raw_error, tab exit $tab_error, late import exit $late_error, see la-bad-import.log, la-raw-import.log, la-bad-tab.log and la-late-import.log"
fi
# True standalone outside any Lake workspace must keep default 200k / no workspace options.
HOME_NAME=la-standalone la_run_lean la-standalone-1 "$w/la-standalone" PureStandalone.lean; c_la_std=$?

la_detail=$(python3 - "$out" "$c_la_b1" "$c_la_noimp" "$c_la_lc" "$c_la_ld" "$c_la_lcc" "$c_la_ldc" "$c_la_depw" \
  "$c_la_lspc" "$c_la_lspd" "$c_la_lspn" "$c_la_lspa" "$c_la_wb1" "$c_la_wl" "$c_la_wb2" \
  "$c_la_hm200" "$c_la_hm200w" "$c_la_hm20" "$c_la_hw20" "$c_la_hw200" "$c_la_hw20b" \
  "$c_la_dg" "$c_la_dne" "$c_la_dtr" "$c_la_dty" "$c_la_duk" "$c_la_dwt" \
  "$c_la_sni1" "$c_la_snic" "$c_la_swi1" "$c_la_swic" "$c_la_sniw" "$c_la_swiw" "$c_la_shni" "$c_la_shwi" "$c_la_std" <<'PY'
import json, pathlib, sys
out = pathlib.Path(sys.argv[1])
codes = [int(x) for x in sys.argv[2:]]
(c_b1, c_noimp, c_lc, c_ld, c_lcc, c_ldc, c_depw,
 c_lspc, c_lspd, c_lspn, c_lspa, c_wb1, c_wl, c_wb2,
 c_hm200, c_hm200w, c_hm20, c_hw20, c_hw200, c_hw20b,
 c_dg, c_dne, c_dtr, c_dty, c_duk, c_dwt,
 c_sni1, c_snic, c_swi1, c_swic, c_sniw, c_swiw, c_shni, c_shwi, c_std) = codes

def rd(name): return (out / f"{name}.log").read_text()

# 1. Cold build parity & scope/precedence/isolation
assert c_b1 == 0, f"la-build-1 failed ({c_b1}): {rd('la-build-1')}"
b1 = rd("la-build-1")
for want in [
    "LADEP_HB=88888",
    "LIBA_HB=22222 EXP=false",
    "LIBB_HB=22222 EXP=false",
    "LIBC_HB=44444 EXP=false DEPFLAG=true",
    "LIBD_HB=55555 EXP=false",
    "LIBW1_HB=40000 EXP=false",
    "LIBW2_HB=20000 EXP=false",
    "LIBSRC_IN=77777",
    "LIBSRC_OUT=20000",
    "EXE_HB=66666",
]:
    assert want in b1, f"la-build-1 missing {want!r}:\n{b1}"

assert c_noimp != 0 and "unknown configuration option 'laDep.flag'" in rd("la-noimp"), f"la-noimp wrong ({c_noimp}): {rd('la-noimp')}"

# `leap lean` declared modules (and combined explicit CLI `-D` over `moreLeanArgs` vs `leanOptions` over both)
assert c_lc == 0 and "LIBC_HB=44444 EXP=false DEPFLAG=true" in rd("la-lean-c"), f"la-lean-c wrong ({c_lc}): {rd('la-lean-c')}"
assert c_ld == 0 and "LIBD_HB=55555 EXP=false" in rd("la-lean-d"), f"la-lean-d wrong ({c_ld}): {rd('la-lean-d')}"
assert c_lcc == 0 and "LIBC_HB=99999 EXP=false DEPFLAG=true" in rd("la-lean-c-cli"), f"la-lean-c-cli wrong ({c_lcc}): {rd('la-lean-c-cli')}"
assert c_ldc == 0 and "LIBD_HB=55555 EXP=false" in rd("la-lean-d-cli"), f"la-lean-d-cli wrong ({c_ldc}): {rd('la-lean-d-cli')}"

# Warm dep moreLeanArgs change
assert c_depw == 0 and "LADEP_HB=77777" in rd("la-dep-warm") and "LIBA_HB=22222" in rd("la-dep-warm"), f"la-dep-warm wrong ({c_depw}): {rd('la-dep-warm')}"

# Editor (`leap serve`)
assert c_lspc == 0 and c_lspd == 0 and c_lspn == 0 and c_lspa == 0
lc_lsp = json.loads(rd("la-lsp-c").splitlines()[-1])
ld_lsp = json.loads(rd("la-lsp-d").splitlines()[-1])
ln_lsp = json.loads(rd("la-lsp-never").splitlines()[-1])
la_lsp = json.loads(rd("la-lsp-always").splitlines()[-1])
assert not lc_lsp["errors"] and any("LIBC_HB=15000 EXP=true" in m for m in lc_lsp["messages"]), f"la-lsp-c wrong: {lc_lsp}"
assert not ld_lsp["errors"] and any("LIBD_HB=55555 EXP=true" in m for m in ld_lsp["messages"]), f"la-lsp-d wrong: {ld_lsp}"
assert ln_lsp["errors"] and any("out of date" in e for e in ln_lsp["errors"]), f"la-lsp-never missed stale dep: {ln_lsp}"
assert not la_lsp["errors"] and any("LIBA_HB=15000 EXP=true" in m for m in la_lsp["messages"]), f"la-lsp-always wrong: {la_lsp}"

# 2. Weak-only build vs `leap lean`
assert c_wb1 == 0 and "WONLY_HB=33333" in rd("la-weak-b1"), f"la-weak-b1 wrong ({c_wb1}): {rd('la-weak-b1')}"
assert c_wl == 0 and "WONLY_HB=200000" in rd("la-weak-lean"), f"la-weak-lean wrong ({c_wl}): {rd('la-weak-lean')}"
assert c_wb2 == 0 and "WONLY_HB=33333" in rd("la-weak-b2") and "Workspace modules up to date" in rd("la-weak-b2"), f"la-weak-b2 wrong ({c_wb2}): {rd('la-weak-b2')}"

# 3. 20k heartbeat enforcement + warm invalidation
assert c_hm200 == 0 and "HB_OPT=200000" in rd("la-hb-more-200"), f"la-hb-more-200 failed ({c_hm200}): {rd('la-hb-more-200')}"
assert c_hm200w == 0 and "Workspace modules up to date" in rd("la-hb-more-200-warm"), f"la-hb-more-200-warm not cached: {rd('la-hb-more-200-warm')}"
assert c_hm20 != 0 and "HB_OPT=20000" in rd("la-hb-more-20") and "heartbeats" in rd("la-hb-more-20").lower(), f"la-hb-more-20 did not enforce 20k ({c_hm20}): {rd('la-hb-more-20')}"
assert c_hw20 != 0 and "HB_OPT=20000" in rd("la-hb-weak-20") and "heartbeats" in rd("la-hb-weak-20").lower(), f"la-hb-weak-20 did not enforce 20k ({c_hw20}): {rd('la-hb-weak-20')}"
assert c_hw200 == 0 and "HB_OPT=200000" in rd("la-hb-weak-200"), f"la-hb-weak-200 failed ({c_hw200}): {rd('la-hb-weak-200')}"
assert c_hw20b != 0 and "HB_OPT=20000" in rd("la-hb-weak-20-again") and "heartbeats" in rd("la-hb-weak-20-again").lower(), f"la-hb-weak-20-again reused stale 200k cache ({c_hw20b}): {rd('la-hb-weak-20-again')}"

# 4. Diagnostics
assert c_dg == 0, f"la-diag-good failed ({c_dg}): {rd('la-diag-good')}"
assert c_dne != 0 and "invalid -D parameter, argument must contain '='" in rd("la-diag-noeq"), f"la-diag-noeq wrong: {rd('la-diag-noeq')}"
assert c_dtr != 0 and "invalid -D parameter, argument must contain '='" in rd("la-diag-trail"), f"la-diag-trail wrong: {rd('la-diag-trail')}"
assert c_dty != 0 and "must be a natural number" in rd("la-diag-type"), f"la-diag-type wrong: {rd('la-diag-type')}"
assert c_duk != 0 and "unknown configuration option 'unknownOpt'" in rd("la-diag-unk"), f"la-diag-unk wrong: {rd('la-diag-unk')}"
assert c_dwt != 0 and "must be a natural number" in rd("la-diag-wtype"), f"la-diag-wtype wrong: {rd('la-diag-wtype')}"

# 5. Workspace scratch files (with/without workspace import, CLI overrides, warm change, root 20k budget, standalone)
assert c_sni1 == 0 and "SCR_NOIMP hb=33333 ppAll=true ppExp=false ppProofs=true ppUniv=false ppNot=true" in rd("la-scr-noimp-1"), f"la-scr-noimp-1 wrong ({c_sni1}): {rd('la-scr-noimp-1')}"
assert c_snic == 0 and "SCR_NOIMP hb=88888 ppAll=true ppExp=false ppProofs=true ppUniv=false ppNot=true" in rd("la-scr-noimp-cli"), f"la-scr-noimp-cli wrong ({c_snic}): {rd('la-scr-noimp-cli')}"
assert c_swi1 == 0 and "SCR_WITHIMP dep=42 hb=33333 ppAll=true ppExp=false ppProofs=true ppUniv=false ppNot=true" in rd("la-scr-wimp-1"), f"la-scr-wimp-1 wrong ({c_swi1}): {rd('la-scr-wimp-1')}"
assert c_swic == 0 and "SCR_WITHIMP dep=42 hb=99999 ppAll=true ppExp=false ppProofs=true ppUniv=false ppNot=true" in rd("la-scr-wimp-cli"), f"la-scr-wimp-cli wrong ({c_swic}): {rd('la-scr-wimp-cli')}"
assert c_sniw == 0 and "SCR_NOIMP hb=20000 ppAll=false ppExp=false ppProofs=false ppUniv=false ppNot=true" in rd("la-scr-noimp-warm"), f"la-scr-noimp-warm wrong ({c_sniw}): {rd('la-scr-noimp-warm')}"
assert c_swiw == 0 and "SCR_WITHIMP dep=42 hb=20000 ppAll=false ppExp=false ppProofs=false ppUniv=false ppNot=true" in rd("la-scr-wimp-warm"), f"la-scr-wimp-warm wrong ({c_swiw}): {rd('la-scr-wimp-warm')}"
assert c_shni != 0 and "heartbeats" in rd("la-scr-hb-noimp").lower(), f"la-scr-hb-noimp did not enforce root 20k ({c_shni}): {rd('la-scr-hb-noimp')}"
assert c_shwi != 0 and "heartbeats" in rd("la-scr-hb-wimp").lower(), f"la-scr-hb-wimp did not enforce root 20k ({c_shwi}): {rd('la-scr-hb-wimp')}"
assert c_std == 0 and "PURE_STANDALONE hb=200000 ppAll=false ppProofs=false" in rd("la-standalone-1"), f"la-standalone-1 wrong ({c_std}): {rd('la-standalone-1')}"

print("scope/precedence/exe/dep-isolation ok, weak build vs lean ok, 20k heartbeat warm invalidation ok, LSP serverOptions+stale-dep ok, scratch root opts+20k ok, diagnostics ok")
PY
)
row lake-lean-args $(( $? == 0 )) "$la_detail"
rm -rf "$w/la-dep" "$w/la-ws" "$w/la-weak" "$w/la-hb" "$w/la-diag" "$w/la-scratch" "$w/la-standalone" "$w/home-la-ws" "$w/home-la-weak" "$w/home-la-hb" "$w/home-la-diag" "$w/home-la-scratch" "$w/home-la-standalone"

# CLI `-Dname=value` support for `leap lean` (standalone, scratch, declared target, declared dependency under
# `.lake/packages`), matching stock Lean 4.36 two-phase validation (`Shell.lean:264-276`), exact-key setup merge
# (`Elab/Frontend.lean:306`), `reparseOptions`, stock `.olean` isolation, and dependency-set isolation.
dashd_dir="$w/dashd"
dashd_home="$w/home-dashd"
mkdir -p "$dashd_dir" "$dashd_home/.cache/leap/toolchains" "$dashd_dir/bin"
ln -sfn "$set" "$dashd_home/.cache/leap/toolchains/$LEAN_ELAN"
for shared_cache in native prepared image-hashes; do
  [ -e "$HOME/.cache/leap/$shared_cache" ] && ln -sfn "$HOME/.cache/leap/$shared_cache" "$dashd_home/.cache/leap/$shared_cache"
done
ln -sfn "$BIN" "$dashd_dir/bin/leap"
ln -sfn "$BIN" "$dashd_dir/bin/lake"
ln -sfn "$BIN" "$dashd_dir/bin/lean"

dashd_detail=$(
  set -euo pipefail
  LEAP="$dashd_dir/bin/leap"
  LAKE="$dashd_dir/bin/lake"
  LEAN="$dashd_dir/bin/lean"
  run_in() {
    local d=$1; shift
    (cd "$d" && HOME="$dashd_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  expect_ok_has() {
    local d=$1 needle=$2; shift 2
    local txt
    txt=$(run_in "$d" "$@") || { echo "unexpected fail ($*): ${txt: -300}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$needle" || { echo "missing '$needle' in ($*): ${txt: -300}"; exit 1; }
  }
  expect_fail_has() {
    local d=$1 needle=$2; shift 2
    local txt rc=0
    txt=$(run_in "$d" "$@") || rc=$?
    [ "$rc" -ne 0 ] || { echo "expected fail ($*) got 0: ${txt: -300}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$needle" || { echo "missing '$needle' in fail ($*): ${txt: -300}"; exit 1; }
  }

  # 1. Standalone (`import Lean` + Init-only) + shims + two-phase validation + `weak.Elab.async=false`
  mkdir -p "$dashd_dir/standalone"
  cat > "$dashd_dir/standalone/Check.lean" <<'LEAN'
import Lean
open Lean
run_meta do
  logInfo m!"A:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}/async={Lean.Elab.async.get (← getOptions)}"
set_option maxHeartbeats 31415 in
run_meta do
  logInfo m!"B:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}"
run_meta do
  logInfo m!"C:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}"
LEAN
  cat > "$dashd_dir/standalone/InitOnly.lean" <<'LEAN'
def sumTo : Nat → Nat | 0 => 0 | n + 1 => (n + 1) + sumTo n
theorem heavy : sumTo 15 = 120 ∧ (∀ a b c d : Nat, a + b + c + d = d + c + b + a) := by
  constructor
  · decide
  · intro a b c d; omega
LEAN
  expect_ok_has "$dashd_dir/standalone" "A:200000/200000000/async=true" "$LEAP" lean Check.lean
  expect_fail_has "$dashd_dir/standalone" "heartbeats" "$LEAP" lean -DmaxHeartbeats=1 Check.lean
  txt=$(run_in "$dashd_dir/standalone" "$LEAP" lean -DmaxHeartbeats=20000 Check.lean)
  printf '%s\n' "$txt" | grep -qF "A:20000/20000000/async=true"
  printf '%s\n' "$txt" | grep -qF "B:31415/31415000"
  printf '%s\n' "$txt" | grep -qF "C:20000/20000000"
  expect_ok_has "$dashd_dir/standalone" "A:20000/20000000/async=true" "$LEAP" lean -D maxHeartbeats=20000 Check.lean
  expect_ok_has "$dashd_dir/standalone" "A:20000/20000000/async=true" "$LEAP" lean -Dweak.maxHeartbeats=bad -Dweak.maxHeartbeats=20000 Check.lean
  expect_fail_has "$dashd_dir/standalone" "must be a natural number" "$LEAP" lean -DmaxHeartbeats=bad -DmaxHeartbeats=20000 Check.lean
  expect_ok_has "$dashd_dir/standalone" "A:200000/200000000/async=false" "$LEAP" lean -Dweak.Elab.async=false Check.lean
  expect_fail_has "$dashd_dir/standalone" "argument must contain '='" "$LEAP" lean -Dfoo Check.lean
  expect_fail_has "$dashd_dir/standalone" "unknown configuration option 'noSuchOpt'" "$LEAP" lean -DnoSuchOpt=1 Check.lean
  expect_fail_has "$dashd_dir/standalone" "unknown option" "$LEAP" build -DmaxHeartbeats=20000
  expect_ok_has "$dashd_dir/standalone" "A:200000/200000000/async=true" "$LEAP" lean Check.lean
  expect_ok_has "$dashd_dir/standalone" "A:20000/20000000/async=true" "$LAKE" env lean -DmaxHeartbeats=20000 Check.lean
  expect_ok_has "$dashd_dir/standalone" "A:20000/20000000/async=true" "$LEAN" -DmaxHeartbeats=20000 Check.lean
  expect_ok_has "$dashd_dir/standalone" "Built InitOnly" "$LEAP" lean -DmaxHeartbeats=20000 InitOnly.lean
  expect_fail_has "$dashd_dir/standalone" "heartbeats" "$LEAP" lean -DmaxHeartbeats=1 InitOnly.lean

  # 2. Workspace with external dependency under `.lake/packages/extdep`:
  #    - custom option visibility (`extdep.flag` invalid->valid when imported, rejected when unimported, weak ignored)
  #    - prebuilt stock `.olean` + warm default cache + cached-plan Path A & `--reconfigure` Path B
  #    - overridden declared dependency target `.lake/packages/extdep/ExtDep/Mid.lean` excluded from dependency_set
  #    - scratch file importing `ExtDep.Mid`
  mkdir -p "$dashd_dir/ws/App" "$dashd_dir/ws/.lake/packages/extdep/ExtDep"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws/.lake/packages/extdep/lean-toolchain"
  cat > "$dashd_dir/ws/.lake/packages/extdep/lakefile.toml" <<'TOML'
name = "extdep"
defaultTargets = ["ExtDep"]
[[lean_lib]]
name = "ExtDep"
TOML
  cat > "$dashd_dir/ws/.lake/packages/extdep/ExtDep/Base.lean" <<'LEAN'
import Lean
register_option extdep.flag : Bool := { defValue := false, descr := "custom option" }
open Lean
run_meta do logInfo m!"BASE:{Lean.maxHeartbeats.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws/.lake/packages/extdep/ExtDep/Mid.lean" <<'LEAN'
import Lean
import ExtDep.Base
open Lean
run_meta do
  logInfo m!"MID:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}/flag={extdep.flag.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws/.lake/packages/extdep/ExtDep/Top.lean" <<'LEAN'
import ExtDep.Mid
def extTop : Nat := 1
LEAN
  cat > "$dashd_dir/ws/.lake/packages/extdep/ExtDep.lean" <<'LEAN'
import ExtDep.Top
LEAN
  cat > "$dashd_dir/ws/lakefile.toml" <<'TOML'
name = "app"
defaultTargets = ["App"]
[[require]]
name = "extdep"
path = ".lake/packages/extdep"
[[lean_lib]]
name = "App"
TOML
  cat > "$dashd_dir/ws/App/Main.lean" <<'LEAN'
import Lean
import ExtDep.Mid
open Lean
run_meta do
  logInfo m!"MAIN:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}/flag={extdep.flag.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws/App/NoDep.lean" <<'LEAN'
import Lean
open Lean
run_meta do logInfo m!"NODEP:{Lean.maxHeartbeats.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws/App.lean" <<'LEAN'
import App.Main
import App.NoDep
LEAN
  cat > "$dashd_dir/ws/Scratch.lean" <<'LEAN'
import Lean
import ExtDep.Mid
open Lean
run_meta do logInfo m!"SCR:{Lean.maxHeartbeats.get (← getOptions)}/{(← readThe Core.Context).maxHeartbeats}"
LEAN

  # Cold overridden run on declared dependency target under `.lake/packages/extdep`
  txt=$(run_in "$dashd_dir/ws" "$LEAP" lean -DmaxHeartbeats=20000 .lake/packages/extdep/ExtDep/Mid.lean)
  printf '%s\n' "$txt" | grep -qF "BASE:200000"
  printf '%s\n' "$txt" | grep -qF "MID:20000/20000000/flag=false"
  [ ! -d "$dashd_dir/ws/.lake/leap/set" ]

  # Prebuild stock `.olean`s and prime default workspace build
  (cd "$dashd_dir/ws" && "$TC/lake" build) >/dev/null 2>&1
  # Let stock `.olean` mtimes settle past `plan_cache`'s 2s `RACY` window so `leap build`
  # writes a settled `dependency-set.json` memo that later non-overridden `leap lean` calls hit.
  sleep 3
  run_in "$dashd_dir/ws" "$LEAP" build >/dev/null
  set_before=$(cd "$dashd_dir/ws/.lake/leap" && sha256sum dependency-set.json set/modules.txt set/artifacts/* | sha256sum)

  # Overridden dependency target under warm workspace: must NOT vanish as present in dependency_set!
  expect_fail_has "$dashd_dir/ws" "heartbeats" "$LEAP" lean -DmaxHeartbeats=1 .lake/packages/extdep/ExtDep/Mid.lean
  expect_ok_has "$dashd_dir/ws" "MID:20000/20000000/flag=false" "$LEAP" lean -DmaxHeartbeats=20000 .lake/packages/extdep/ExtDep/Mid.lean
  expect_ok_has "$dashd_dir/ws" "MID:200000/200000000/flag=true" "$LEAP" lean -Dextdep.flag=bad -Dextdep.flag=true .lake/packages/extdep/ExtDep/Mid.lean
  run_in "$dashd_dir/ws" "$LEAP" lean .lake/packages/extdep/ExtDep/Mid.lean >/dev/null

  # Declared root target with prebuilt stock `.olean` + warm cache (Path A cached plan & Path B --reconfigure)
  expect_ok_has "$dashd_dir/ws" "MAIN:200000/200000000/flag=false" "$LEAP" lean App/Main.lean
  expect_fail_has "$dashd_dir/ws" "heartbeats" "$LEAP" lean -DmaxHeartbeats=1 App/Main.lean
  expect_fail_has "$dashd_dir/ws" "heartbeats" "$LEAP" lean --reconfigure -DmaxHeartbeats=1 App/Main.lean
  expect_ok_has "$dashd_dir/ws" "MAIN:20000/20000000/flag=true" "$LEAP" lean -DmaxHeartbeats=20000 -Dextdep.flag=bad -Dextdep.flag=true App/Main.lean
  expect_ok_has "$dashd_dir/ws" "MAIN:200000/200000000/flag=false" "$LEAP" lean App/Main.lean

  # Option visibility: unimported custom option fails unless weak-prefixed
  expect_fail_has "$dashd_dir/ws" "unknown configuration option 'extdep.flag'" "$LEAP" lean -Dextdep.flag=true App/NoDep.lean
  expect_ok_has "$dashd_dir/ws" "NODEP:200000" "$LEAP" lean -Dweak.extdep.flag=true App/NoDep.lean

  # Scratch file inside workspace
  expect_fail_has "$dashd_dir/ws" "heartbeats" "$LEAP" lean -DmaxHeartbeats=1 Scratch.lean
  expect_ok_has "$dashd_dir/ws" "SCR:20000/20000000" "$LEAP" lean -DmaxHeartbeats=20000 Scratch.lean
  expect_ok_has "$dashd_dir/ws" "SCR:200000/200000000" "$LEAP" lean Scratch.lean

  # Default workspace set and dependency-set.json memo stayed byte-for-byte unchanged
  set_after=$(cd "$dashd_dir/ws/.lake/leap" && sha256sum dependency-set.json set/modules.txt set/artifacts/* | sha256sum)
  [ "$set_before" = "$set_after" ] || { echo "default workspace set or dependency-set.json changed"; exit 1; }

  # 3. Exact-key setup merge: strong CLI vs weak Lake setup AND weak CLI vs strong/weak Lake setup
  mkdir -p "$dashd_dir/ws-weak" "$dashd_dir/ws-strong"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws-weak/lean-toolchain"
  cat > "$dashd_dir/ws-weak/lakefile.toml" <<'TOML'
name = "wsweak"
defaultTargets = ["WsWeak"]
[leanOptions]
weak.maxHeartbeats = 20000
[[lean_lib]]
name = "WsWeak"
TOML
  cat > "$dashd_dir/ws-weak/WsWeak.lean" <<'LEAN'
import Lean
open Lean
run_meta do logInfo m!"WEAK:{Lean.maxHeartbeats.get (← getOptions)}"
LEAN
  expect_ok_has "$dashd_dir/ws-weak" "WEAK:12345" "$LEAP" lean -DmaxHeartbeats=12345 WsWeak.lean
  expect_ok_has "$dashd_dir/ws-weak" "WEAK:20000" "$LEAP" lean -Dweak.maxHeartbeats=bad WsWeak.lean

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws-strong/lean-toolchain"
  cat > "$dashd_dir/ws-strong/lakefile.toml" <<'TOML'
name = "wsstrong"
defaultTargets = ["WsStrong"]
[leanOptions]
maxHeartbeats = 20000
[[lean_lib]]
name = "WsStrong"
TOML
  cat > "$dashd_dir/ws-strong/WsStrong.lean" <<'LEAN'
import Lean
open Lean
run_meta do logInfo m!"STRONG:{Lean.maxHeartbeats.get (← getOptions)}/pp={Lean.pp.all.get (← getOptions)}"
LEAN
  expect_ok_has "$dashd_dir/ws-strong" "STRONG:20000/pp=true" "$LEAP" lean -DmaxHeartbeats=1 -Dpp.all=true WsStrong.lean
  expect_fail_has "$dashd_dir/ws-strong" "must be a natural number" "$LEAP" lean -Dweak.maxHeartbeats=bad WsStrong.lean
  expect_fail_has "$dashd_dir/ws-strong" "must be a natural number" "$LEAP" lean -DmaxHeartbeats=bad WsStrong.lean

  # Reclaim intermediate dependency-set snapshots before section 4 so peak temp disk stays small.
  rm -rf "$dashd_home/.cache/leap/sets" "$dashd_home/.cache/leap/snapshots" "$dashd_home/.cache/leap/startup"

  # 4. Raw-lean shim mode (`leap env lean`, `lake env lean`, `lean` shim) vs Lake setup (`leap lean`):
  #    - `ws-weak`: `leap env lean -Dweak.maxHeartbeats=bad` fails (no Lake setup override), matching stock `lake env lean`.
  expect_fail_has "$dashd_dir/ws-weak" "must be a natural number" "$LEAP" env lean -Dweak.maxHeartbeats=bad WsWeak.lean
  expect_fail_has "$dashd_dir/ws-weak" "must be a natural number" "$LEAN" -Dweak.maxHeartbeats=bad WsWeak.lean
  expect_fail_has "$dashd_dir/ws-weak" "argument must contain '='" "$LEAP" env lean -Dfoo WsWeak.lean
  expect_fail_has "$dashd_dir/ws-weak" "must be a natural number" "$LEAP" env lean -DmaxHeartbeats=abc WsWeak.lean
  expect_fail_has "$dashd_dir/ws-weak" "unknown configuration option 'noSuchOpt'" "$LEAP" env lean -DnoSuchOpt=1 WsWeak.lean

  #    - Looser workspace (`maxHeartbeats = 200000, warningAsError = false`):
  #      explicit `20k` + `warningAsError=true` WIN under `leap env lean` / `lake env lean` / `lean` shim,
  #      while `leap lean` matches stock `lake lean` (`--setup` overrides matching keys).
  mkdir -p "$dashd_dir/ws-loose"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws-loose/lean-toolchain"
  cat > "$dashd_dir/ws-loose/lakefile.toml" <<'TOML'
name = "wsloose"
defaultTargets = ["WsLoose"]
[leanOptions]
maxHeartbeats = 200000
warningAsError = false
[[lean_lib]]
name = "WsLoose"
TOML
  cat > "$dashd_dir/ws-loose/WsLoose.lean" <<'LEAN'
import Lean
open Lean
run_meta do
  logInfo m!"LOOSE:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}"
def looseWarn (x : Nat) : Nat := 0
LEAN
  (cd "$dashd_dir/ws-loose" && "$TC/lake" build) >/dev/null 2>&1
  run_in "$dashd_dir/ws-loose" "$LEAP" build >/dev/null
  expect_ok_has "$dashd_dir/ws-loose" "LOOSE:200000/we=false" "$LEAP" lean -DmaxHeartbeats=20000 -DwarningAsError=true WsLoose.lean
  expect_ok_has "$dashd_dir/ws-loose" "LOOSE:20000/we=false" "$LEAP" env lean -DmaxHeartbeats=20000 WsLoose.lean
  expect_fail_has "$dashd_dir/ws-loose" "linter.unusedVariables" "$LEAP" env lean -DmaxHeartbeats=20000 -DwarningAsError=true WsLoose.lean
  expect_fail_has "$dashd_dir/ws-loose" "linter.unusedVariables" "$LAKE" env lean -DmaxHeartbeats=20000 -DwarningAsError=true WsLoose.lean
  expect_fail_has "$dashd_dir/ws-loose" "linter.unusedVariables" "$LEAN" -DmaxHeartbeats=20000 -DwarningAsError=true WsLoose.lean
  expect_ok_has "$dashd_dir/ws-loose" "LOOSE:200000/we=false" "$LEAP" lean WsLoose.lean

  #    - Strict workspace (`maxHeartbeats = 20000, warningAsError = true, autoImplicit = false`) + dep package (`maxHeartbeats = 50000`):
  #      absent flags use raw Lean defaults; explicit flags work in both directions; prebuilt stock `.olean` and
  #      warm default cache never bypass raw mode; dep settings and default `.lake/leap/set` stay preserved.
  mkdir -p "$dashd_dir/ws-strict/App" "$dashd_dir/ws-strict/.lake/packages/sdep/SDep"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws-strict/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dashd_dir/ws-strict/.lake/packages/sdep/lean-toolchain"
  cat > "$dashd_dir/ws-strict/.lake/packages/sdep/lakefile.toml" <<'TOML'
name = "sdep"
defaultTargets = ["SDep"]
[leanOptions]
maxHeartbeats = 50000
[[lean_lib]]
name = "SDep"
TOML
  cat > "$dashd_dir/ws-strict/.lake/packages/sdep/SDep/Base.lean" <<'LEAN'
import Lean
open Lean
run_meta do logInfo m!"SBASE:{Lean.maxHeartbeats.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws-strict/.lake/packages/sdep/SDep/Mid.lean" <<'LEAN'
import Lean
import SDep.Base
open Lean
run_meta do logInfo m!"SMID:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws-strict/.lake/packages/sdep/SDep.lean" <<'LEAN'
import SDep.Mid
LEAN
  cat > "$dashd_dir/ws-strict/lakefile.toml" <<'TOML'
name = "strictapp"
defaultTargets = ["App"]
moreLeanArgs = ["-Dpp.all=true"]
weakLeanArgs = ["-Dpp.explicit=true"]
[leanOptions]
maxHeartbeats = 20000
warningAsError = true
autoImplicit = false
[[require]]
name = "sdep"
path = ".lake/packages/sdep"
[[lean_lib]]
name = "App"
TOML
  cat > "$dashd_dir/ws-strict/App/Clean.lean" <<'LEAN'
import Lean
import SDep.Mid
open Lean
run_meta do
  logInfo m!"CLEAN:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}/ai={Lean.Elab.autoImplicit.get (← getOptions)}/pp={Lean.pp.all.get (← getOptions)}/exp={Lean.pp.explicit.get (← getOptions)}"
LEAN
  cat > "$dashd_dir/ws-strict/App/Strict.lean" <<'LEAN'
import Lean
import SDep.Mid
open Lean
run_meta do
  logInfo m!"STRICT:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}/ai={Lean.Elab.autoImplicit.get (← getOptions)}"
def strictWarn (x : Nat) : Nat := 0
LEAN
  cat > "$dashd_dir/ws-strict/App/AutoImp.lean" <<'LEAN'
import SDep.Mid
def autoId (x : α) : α := x
#eval IO.println "AUTOIMP_OK"
LEAN
  cat > "$dashd_dir/ws-strict/App.lean" <<'LEAN'
import App.Clean
LEAN
  cat > "$dashd_dir/ws-strict/ScratchImp.lean" <<'LEAN'
import Lean
import SDep.Mid
open Lean
run_meta do
  logInfo m!"SCRIMP:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}/ai={Lean.Elab.autoImplicit.get (← getOptions)}/pp={Lean.pp.all.get (← getOptions)}"
def scrImpWarn (x : Nat) : Nat := 0
LEAN
  cat > "$dashd_dir/ws-strict/ScratchOnly.lean" <<'LEAN'
import Lean
open Lean
run_meta do
  logInfo m!"SCRONLY:{Lean.maxHeartbeats.get (← getOptions)}/we={Lean.warningAsError.get (← getOptions)}/ai={Lean.Elab.autoImplicit.get (← getOptions)}/pp={Lean.pp.all.get (← getOptions)}"
def scrOnlyWarn (x : Nat) : Nat := 0
LEAN
  # Cold RawLean on declared dependency target: SDep.Base preserves Lake 50000 (cached, silent on stdout), SDep.Mid runs raw 200000, no `.lake/leap/set` created
  txt=$(run_in "$dashd_dir/ws-strict" "$LEAP" env lean .lake/packages/sdep/SDep/Mid.lean)
  printf '%s\n' "$txt" | grep -qF "SMID:200000/we=false"
  if printf '%s\n' "$txt" | grep -qF "SBASE:50000"; then echo "RawLean leaked dep logInfo SBASE:50000"; exit 1; fi
  [ ! -d "$dashd_dir/ws-strict/.lake/leap/set" ]
  expect_ok_has "$dashd_dir/ws-strict" "SBASE:50000" "$LEAP" lean .lake/packages/sdep/SDep/Base.lean

  # Prebuild stock `.olean`s and warm default `leap build`
  (cd "$dashd_dir/ws-strict" && "$TC/lake" build App) >/dev/null 2>&1
  # Let stock `.olean` mtimes settle past `plan_cache`'s 2s `RACY` window so `leap build`
  # writes a settled `dependency-set.json` memo that later non-overridden `leap lean` calls hit.
  sleep 3
  run_in "$dashd_dir/ws-strict" "$LEAP" build App >/dev/null
  strict_set_before=$(cd "$dashd_dir/ws-strict/.lake/leap" && sha256sum dependency-set.json set/modules.txt set/artifacts/* | sha256sum)

  # LakeSetup vs RawLean on prebuilt/warm Clean target (Path A cached plan + Path B -R reconfigure + shim warm)
  # Also verifies LakeSetup keeps `moreLeanArgs` (`pp=true`) without `weakLeanArgs` (`exp=false`), while RawLean ignores both (`pp=false/exp=false`).
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:20000/we=true/ai=false/pp=true/exp=false" "$LEAP" lean App/Clean.lean
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:200000/we=false/ai=true/pp=false/exp=false" "$LEAP" env lean App/Clean.lean
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:200000/we=false/ai=true/pp=false/exp=false" "$LEAP" -R env lean App/Clean.lean
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:200000/we=false/ai=true/pp=false/exp=false" "$LAKE" env lean App/Clean.lean
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:200000/we=false/ai=true/pp=false/exp=false" "$LEAN" App/Clean.lean
  expect_fail_has "$dashd_dir/ws-strict" "heartbeats" "$LEAP" env lean -DmaxHeartbeats=1 App/Clean.lean
  expect_ok_has "$dashd_dir/ws-strict" "CLEAN:20000/we=true/ai=false/pp=true/exp=false" "$LEAP" lean App/Clean.lean

  # Strict warning + autoImplicit targets: LakeSetup fails, RawLean succeeds without flags and obeys explicit flags
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" lean App/Strict.lean
  expect_ok_has "$dashd_dir/ws-strict" "STRICT:200000/we=false/ai=true" "$LEAP" env lean App/Strict.lean
  expect_ok_has "$dashd_dir/ws-strict" "STRICT:200000/we=false/ai=true" "$LEAN" App/Strict.lean
  expect_ok_has "$dashd_dir/ws-strict" "STRICT:20000/we=false/ai=true" "$LEAP" env lean -DmaxHeartbeats=20000 -DwarningAsError=false App/Strict.lean
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" env lean -DmaxHeartbeats=20000 -DwarningAsError=true App/Strict.lean
  expect_fail_has "$dashd_dir/ws-strict" "heartbeats" "$LEAP" env lean -DmaxHeartbeats=1 -DwarningAsError=false App/Strict.lean
  expect_fail_has "$dashd_dir/ws-strict" "Unknown identifier" "$LEAP" lean App/AutoImp.lean
  expect_ok_has "$dashd_dir/ws-strict" "AUTOIMP_OK" "$LEAP" env lean App/AutoImp.lean
  expect_ok_has "$dashd_dir/ws-strict" "AUTOIMP_OK" "$LEAN" App/AutoImp.lean

  # Declared dependency target in RawLean: target runs raw, its dep SDep.Base preserves 50000, default set unchanged
  expect_ok_has "$dashd_dir/ws-strict" "SMID:200000/we=false" "$LEAP" env lean .lake/packages/sdep/SDep/Mid.lean
  expect_ok_has "$dashd_dir/ws-strict" "SMID:20000/we=false" "$LEAP" env lean -DmaxHeartbeats=20000 .lake/packages/sdep/SDep/Mid.lean
  expect_ok_has "$dashd_dir/ws-strict" "SMID:50000/we=false" "$LEAP" lean -Dpp.all=true .lake/packages/sdep/SDep/Mid.lean
  run_in "$dashd_dir/ws-strict" "$LEAP" lean .lake/packages/sdep/SDep/Mid.lean >/dev/null

  # Workspace scratch files (with and without workspace imports): LakeSetup inherits rootLeanOptions+rootLeanArgs (fails on warning),
  # while RawLean ignores rootLeanOptions+rootLeanArgs (`200000/we=false/ai=true/pp=false`) and honors explicit `-D`.
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" lean ScratchImp.lean
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" lean ScratchOnly.lean
  expect_ok_has "$dashd_dir/ws-strict" "SCRIMP:200000/we=false/ai=true/pp=false" "$LEAP" env lean ScratchImp.lean
  expect_ok_has "$dashd_dir/ws-strict" "SCRIMP:200000/we=false/ai=true/pp=false" "$LEAN" ScratchImp.lean
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" env lean -DwarningAsError=true ScratchImp.lean
  expect_ok_has "$dashd_dir/ws-strict" "SCRONLY:200000/we=false/ai=true/pp=false" "$LEAP" env lean ScratchOnly.lean
  expect_ok_has "$dashd_dir/ws-strict" "SCRONLY:200000/we=false/ai=true/pp=false" "$LEAN" ScratchOnly.lean
  expect_fail_has "$dashd_dir/ws-strict" "linter.unusedVariables" "$LEAP" env lean -DwarningAsError=true ScratchOnly.lean

  # Strict workspace default set and dependency-set.json stayed byte-for-byte unchanged
  strict_set_after=$(cd "$dashd_dir/ws-strict/.lake/leap" && sha256sum dependency-set.json set/modules.txt set/artifacts/* | sha256sum)
  [ "$strict_set_before" = "$strict_set_after" ] || { echo "strict workspace set or dependency-set.json changed"; exit 1; }

  echo "ok (standalone, Init-only, shims, raw-lean vs setup, loose/strict workspaces, dep target, scratch, unchanged default sets)"
) 2>&1
dashd_rc=$?
row lean-dash-d $(( dashd_rc == 0 )) "$dashd_detail"
rm -rf "$dashd_dir" "$dashd_home"

# lake-config-coexistence: stock Lake and Leap must keep disjoint config caches (`.lake/config` vs `.lake/leap/config`)
# across cold/warm `stock -> leap lean/build/test/lake-options -> stock`, root `lakefile.toml` + dep `lakefile.lean`
# (`.lake/config/1/lakefile.olean`), native C `moreLinkObjs` + `lakefile.lean`, reverse `cold leap -> stock -> warm leap`,
# and concurrent stock + Leap / Leap + Leap invocations.
lcfg_dir="$w/lake-config-coexistence"
lcfg_home="$w/home-lake-config-coexistence"
mkdir -p "$lcfg_dir/bin" "$lcfg_home/.cache/leap/toolchains"
ln -sfn "$set" "$lcfg_home/.cache/leap/toolchains/$LEAN_ELAN"
for shared_cache in native prepared image-hashes; do
  [ -e "$HOME/.cache/leap/$shared_cache" ] && ln -sfn "$HOME/.cache/leap/$shared_cache" "$lcfg_home/.cache/leap/$shared_cache"
done
ln -sfn "$BIN" "$lcfg_dir/bin/leap"
ln -sfn "$BIN" "$lcfg_dir/bin/lake"
ln -sfn "$BIN" "$lcfg_dir/bin/lean"
ln -sfn "$BIN" "$lcfg_dir/bin/leap-elab"
lcfg_detail=$(
  set -euo pipefail
  LEAP="$lcfg_dir/bin/leap"
  LEAN="$lcfg_dir/bin/lean"
  LEAP_ELAB="$lcfg_dir/bin/leap-elab"
  snap_dir() {
    local d=$1
    if [ ! -d "$d" ]; then echo "ABSENT"; return; fi
    (cd "$d" && find . -type f | LC_ALL=C sort | xargs -r sha256sum)
  }
  check_leap_traces() {
    local d=$1 count=0
    for t in "$d"/*/lakefile.olean.trace; do
      [ -f "$t" ] || continue
      count=$((count + 1))
      grep -q '"leanHash": "leap-' "$t" || { echo "non-leap leanHash in $t"; exit 1; }
    done
    [ "$count" -gt 0 ] || { echo "no leap config traces under $d"; exit 1; }
  }
  run_lcfg() {
    local dir=$1; shift
    (cd "$dir" && HOME="$lcfg_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@")
  }

  # 1. Root lakefile.toml + dep lakefile.lean (`.lake/config/1/lakefile.olean`): stock -> leap lean (cold & warm) -> stock
  mkdir -p "$lcfg_dir/ws-dep/dep"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$lcfg_dir/ws-dep/dep/lean-toolchain"
  cat > "$lcfg_dir/ws-dep/dep/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package depcfg
@[default_target]
lean_lib DepCfg
run_cmd Lean.logWarning "configuration diagnostic"
LEAN
  printf 'def depCfgVal : Nat := 7\n' > "$lcfg_dir/ws-dep/dep/DepCfg.lean"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$lcfg_dir/ws-dep/lean-toolchain"
  cat > "$lcfg_dir/ws-dep/lakefile.toml" <<'TOML'
name = "rootcfg"
defaultTargets = ["RootCfg"]
[[require]]
name = "depcfg"
path = "dep"
[[lean_lib]]
name = "RootCfg"
TOML
  printf 'import DepCfg\ndef rootCfgVal : Nat := depCfgVal + 1\n' > "$lcfg_dir/ws-dep/RootCfg.lean"

  (cd "$lcfg_dir/ws-dep" && "$TC/lake" build) >/dev/null 2>&1
  snap1=$(snap_dir "$lcfg_dir/ws-dep/.lake/config")
  printf '%s\n' "$snap1" | grep -q "1/lakefile.olean"
  cold1=$(run_lcfg "$lcfg_dir/ws-dep" "$LEAP" lean RootCfg.lean 2>&1)
  [ "$(grep -c 'warning: .*dep/lakefile.lean:6:0: configuration diagnostic' <<< "$cold1")" = 1 ] || { echo "$cold1"; exit 1; }
  [ "$(snap_dir "$lcfg_dir/ws-dep/.lake/config")" = "$snap1" ] || { echo "cold leap lean clobbered .lake/config/1"; exit 1; }
  check_leap_traces "$lcfg_dir/ws-dep/.lake/leap/config"
  warm1=$(run_lcfg "$lcfg_dir/ws-dep" "$LEAP" lean RootCfg.lean 2>&1)
  printf '%s\n' "$warm1" | grep -q "Using cached workspace plan"
  [ "$(snap_dir "$lcfg_dir/ws-dep/.lake/config")" = "$snap1" ] || { echo "warm leap lean clobbered .lake/config/1"; exit 1; }
  ! grep -q 'configuration diagnostic' <<< "$warm1" || { echo "$warm1"; exit 1; }
  run_lcfg "$lcfg_dir/ws-dep" "$LEAP" build >/dev/null
  # The user cache stays warm when only the workspace is cleaned.
  mv "$lcfg_dir/ws-dep/.lake/leap" "$lcfg_dir/first-load"
  fresh=$(run_lcfg "$lcfg_dir/ws-dep" "$LEAP" build 2>&1)
  [ "$(grep -c 'warning: .*dep/lakefile.lean:6:0: configuration diagnostic' <<< "$fresh")" = 1 ] || { echo "$fresh"; exit 1; }
  # An update can elaborate the configuration before a build first imports it.
  mv "$lcfg_dir/ws-dep/.lake/leap" "$lcfg_dir/second-load"
  updated=$(run_lcfg "$lcfg_dir/ws-dep" "$lcfg_dir/bin/lake" update 2>&1)
  [ "$(grep -c 'warning: .*dep/lakefile.lean:6:0: configuration diagnostic' <<< "$updated")" = 1 ] || { echo "$updated"; exit 1; }
  run_lcfg "$lcfg_dir/ws-dep" "$LEAP" build >/dev/null
  mv "$lcfg_dir/ws-dep/.lake/leap" "$lcfg_dir/after-update"
  fresh=$(run_lcfg "$lcfg_dir/ws-dep" "$LEAP" build 2>&1)
  [ "$(grep -c 'warning: .*dep/lakefile.lean:6:0: configuration diagnostic' <<< "$fresh")" = 1 ] || { echo "$fresh"; exit 1; }
  run_lcfg "$lcfg_dir/ws-dep" "$LEAP_ELAB" lake-options "$lcfg_dir/ws-dep" RootCfg >/dev/null
  [ "$(snap_dir "$lcfg_dir/ws-dep/.lake/config")" = "$snap1" ] || { echo "leap build/lake-options clobbered .lake/config/1"; exit 1; }
  (cd "$lcfg_dir/ws-dep" && "$TC/lake" build) >/dev/null 2>&1
  [ "$(snap_dir "$lcfg_dir/ws-dep/.lake/config")" = "$snap1" ] || { echo "stock after leap had to rewrite .lake/config/1"; exit 1; }

  # 2. Native preparation + lakefile.lean (root + script test driver)
  mkdir -p "$lcfg_dir/ws-nat/c" "$lcfg_dir/ws-nat/NatCfg"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$lcfg_dir/ws-nat/lean-toolchain"
  printf '#include <stdint.h>\nuint32_t lcfg_add(uint32_t a, uint32_t b) { return a + b; }\n' > "$lcfg_dir/ws-nat/c/add.c"
  cat > "$lcfg_dir/ws-nat/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package natcfg
target add.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"
@[test_driver]
script oktest do return 0
lean_lib NatCfg where
  precompileModules := true
  moreLinkObjs := #[add.o]
@[default_target]
lean_lib NatUse where
  roots := #[`NatUse]
LEAN
  cat > "$lcfg_dir/ws-nat/NatCfg/Basic.lean" <<'LEAN'
namespace NatCfg
@[extern "lcfg_add"]
opaque add (a b : UInt32) : UInt32
end NatCfg
LEAN
  printf 'import NatCfg.Basic\n' > "$lcfg_dir/ws-nat/NatCfg.lean"
  printf 'import NatCfg\n#eval NatCfg.add 20 22\n' > "$lcfg_dir/ws-nat/NatUse.lean"

  (cd "$lcfg_dir/ws-nat" && "$TC/lake" build) >/dev/null 2>&1
  snap2=$(snap_dir "$lcfg_dir/ws-nat/.lake/config")
  printf '%s\n' "$snap2" | grep -q "0/lakefile.olean"
  run_lcfg "$lcfg_dir/ws-nat" "$LEAP" build >/dev/null
  run_lcfg "$lcfg_dir/ws-nat" "$LEAP" build --reconfigure >/dev/null
  run_lcfg "$lcfg_dir/ws-nat" "$LEAP" test >/dev/null
  [ "$(snap_dir "$lcfg_dir/ws-nat/.lake/config")" = "$snap2" ] || { echo "native/test leap run clobbered .lake/config/0"; exit 1; }
  check_leap_traces "$lcfg_dir/ws-nat/.lake/leap/config"
  (cd "$lcfg_dir/ws-nat" && "$TC/lake" build) >/dev/null 2>&1
  [ "$(snap_dir "$lcfg_dir/ws-nat/.lake/config")" = "$snap2" ] || { echo "stock after native leap rewrote .lake/config/0"; exit 1; }

  # 3. Reverse order (cold Leap -> stock -> warm Leap) + concurrent stock & Leap
  mkdir -p "$lcfg_dir/ws-rev/dep"
  cp -a "$lcfg_dir/ws-dep/dep/lean-toolchain" "$lcfg_dir/ws-dep/dep/lakefile.lean" "$lcfg_dir/ws-dep/dep/DepCfg.lean" "$lcfg_dir/ws-rev/dep/"
  cp -a "$lcfg_dir/ws-dep/lean-toolchain" "$lcfg_dir/ws-dep/lakefile.toml" "$lcfg_dir/ws-dep/RootCfg.lean" "$lcfg_dir/ws-rev/"
  run_lcfg "$lcfg_dir/ws-rev" "$LEAP" lean RootCfg.lean >/dev/null
  [ ! -e "$lcfg_dir/ws-rev/.lake/config" ] || { echo "cold leap created .lake/config"; exit 1; }
  snap3_leap=$(snap_dir "$lcfg_dir/ws-rev/.lake/leap/config")
  check_leap_traces "$lcfg_dir/ws-rev/.lake/leap/config"
  (cd "$lcfg_dir/ws-rev" && "$TC/lake" build) >/dev/null 2>&1
  snap3_stock=$(snap_dir "$lcfg_dir/ws-rev/.lake/config")
  [ "$(snap_dir "$lcfg_dir/ws-rev/.lake/leap/config")" = "$snap3_leap" ] || { echo "stock modified .lake/leap/config"; exit 1; }
  warm3=$(run_lcfg "$lcfg_dir/ws-rev" "$LEAP" lean RootCfg.lean 2>&1)
  printf '%s\n' "$warm3" | grep -q "Using cached workspace plan"
  [ "$(snap_dir "$lcfg_dir/ws-rev/.lake/config")" = "$snap3_stock" ] || { echo "warm leap modified .lake/config"; exit 1; }
  [ "$(snap_dir "$lcfg_dir/ws-rev/.lake/leap/config")" = "$snap3_leap" ] || { echo "warm leap modified .lake/leap/config"; exit 1; }

  (cd "$lcfg_dir/ws-rev" && "$TC/lake" build --reconfigure) >/dev/null 2>&1 &
  p_s=$!
  run_lcfg "$lcfg_dir/ws-rev" "$LEAP" lean --reconfigure RootCfg.lean >/dev/null 2>&1 &
  p_l=$!
  wait "$p_s" && wait "$p_l"
  (cd "$lcfg_dir/ws-rev" && "$TC/lake" build) >/dev/null 2>&1
  check_leap_traces "$lcfg_dir/ws-rev/.lake/leap/config"
  run_lcfg "$lcfg_dir/ws-rev" "$LEAP" lean --reconfigure RootCfg.lean >/dev/null 2>&1 &
  p_l1=$!
  run_lcfg "$lcfg_dir/ws-rev" "$LEAP" lean --reconfigure RootCfg.lean >/dev/null 2>&1 &
  p_l2=$!
  wait "$p_l1" && wait "$p_l2"

  # 4. Same-named user script (`lean --run LakeOptions.lean` and `leap env lean --run LakeOptions.lean`):
  # must NEVER rewrite caller's `LEAN_GITHASH` or redirect user file IO under `.lake/config`.
  printf 'STOCK-SENTINEL' > "$lcfg_dir/ws-dep/.lake/config/sentinel.txt"
  cat > "$lcfg_dir/ws-dep/LakeOptions.lean" <<'LEAN'
def main : IO Unit := do
  let gh := (← IO.getEnv "LEAN_GITHASH").getD "<unset>"
  let body ← IO.FS.readFile ".lake/config/sentinel.txt"
  IO.println s!"user-script:gh={gh}:body={body}"
LEAN
  snap_user_before=$(snap_dir "$lcfg_dir/ws-dep/.lake/config")
  user_out1=$(cd "$lcfg_dir/ws-dep" && HOME="$lcfg_home" LEAP_CACHE_URL=http://127.0.0.1:9 LEAN_GITHASH="caller-custom-hash" PATH="$TC:$PATH" "$LEAN" --run LakeOptions.lean)
  [ "$user_out1" = "user-script:gh=caller-custom-hash:body=STOCK-SENTINEL" ] || { echo "lean --run LakeOptions.lean corrupted env/IO: $user_out1"; exit 1; }
  user_out2=$(cd "$lcfg_dir/ws-dep" && HOME="$lcfg_home" LEAP_CACHE_URL=http://127.0.0.1:9 LEAN_GITHASH="caller-custom-hash" PATH="$TC:$PATH" "$LEAP" env lean --run LakeOptions.lean)
  [ "$user_out2" = "user-script:gh=caller-custom-hash:body=STOCK-SENTINEL" ] || { echo "leap env lean --run LakeOptions.lean corrupted env/IO: $user_out2"; exit 1; }
  [ "$(snap_dir "$lcfg_dir/ws-dep/.lake/config")" = "$snap_user_before" ] || { echo "user script LakeOptions.lean modified .lake/config"; exit 1; }
  rm -f "$lcfg_dir/ws-dep/.lake/config/sentinel.txt" "$lcfg_dir/ws-dep/LakeOptions.lean"

  echo "ok (stock->leap->stock, dep lakefile.lean, native+test, reverse leap->stock->leap, concurrent, user LakeOptions.lean)"
) 2>&1
lcfg_rc=$?
row lake-config-coexistence $(( lcfg_rc == 0 )) "$lcfg_detail"
rm -rf "$lcfg_dir" "$lcfg_home"

# dep-warning-replay: warm packed dependency-set warning replay parity across `leap build`, `leap lean`,
# `leap env lean`, and `lean` shim (transitive import scoping, `--wfail`, target-only `warningAsError`,
# stock-converted and `--no-olean` source builds, root-edit warm replay, and dep-edit invalidation).
dwr_dir="$w/dwr"
dwr_home="$w/home-dwr"
mkdir -p "$dwr_dir/ws/App" "$dwr_dir/ws/.lake/packages/extdep/ExtDep" "$dwr_home/.cache/leap/toolchains" "$dwr_dir/bin"
ln -sfn "$set" "$dwr_home/.cache/leap/toolchains/$LEAN_ELAN"
for shared_cache in native prepared image-hashes; do
  [ -e "$HOME/.cache/leap/$shared_cache" ] && ln -sfn "$HOME/.cache/leap/$shared_cache" "$dwr_home/.cache/leap/$shared_cache"
done
ln -sfn "$BIN" "$dwr_dir/bin/leap"
ln -sfn "$BIN" "$dwr_dir/bin/lake"
ln -sfn "$BIN" "$dwr_dir/bin/lean"

dwr_detail=$(
  set -euo pipefail
  LEAP="$dwr_dir/bin/leap"
  LEAN="$dwr_dir/bin/lean"
  ws="$dwr_dir/ws"
  run_in() {
    (cd "$ws" && HOME="$dwr_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  expect_ok_has() {
    local needle=$1; shift
    local txt
    txt=$(run_in "$@") || { echo "unexpected fail ($*): ${txt: -300}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$needle" || { echo "missing '$needle' in ($*): ${txt: -300}"; exit 1; }
  }
  expect_ok_count_eq() {
    local want=$1 needle=$2; shift 2
    local txt cnt
    txt=$(run_in "$@") || { echo "unexpected fail ($*): ${txt: -300}"; exit 1; }
    cnt=$(printf '%s\n' "$txt" | grep -cF -- "warning:" || true)
    local mcnt
    mcnt=$(printf '%s\n' "$txt" | grep -cF -- "$needle" || true)
    [ "$mcnt" -eq "$want" ] || { echo "expected $want matches of '$needle' (got $mcnt, warn_lines=$cnt) in ($*): ${txt: -300}"; exit 1; }
  }
  expect_fail_count_eq() {
    local want=$1 needle=$2; shift 2
    local txt rc=0 mcnt
    txt=$(run_in "$@") || rc=$?
    [ "$rc" -ne 0 ] || { echo "expected fail ($*) got 0: ${txt: -300}"; exit 1; }
    mcnt=$(printf '%s\n' "$txt" | grep -cF -- "$needle" || true)
    [ "$mcnt" -eq "$want" ] || { echo "expected $want matches of '$needle' in fail (got $mcnt) in ($*): ${txt: -300}"; exit 1; }
  }
  expect_ok_lacks() {
    local needle=$1; shift
    local txt
    txt=$(run_in "$@") || { echo "unexpected fail ($*): ${txt: -300}"; exit 1; }
    if printf '%s\n' "$txt" | grep -qF -- "$needle"; then
      echo "unexpected '$needle' in ($*): ${txt: -300}"; exit 1
    fi
  }
  expect_fail_has() {
    local needle=$1; shift
    local txt rc=0
    txt=$(run_in "$@") || rc=$?
    [ "$rc" -ne 0 ] || { echo "expected fail ($*) got 0: ${txt: -300}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$needle" || { echo "missing '$needle' in fail ($*): ${txt: -300}"; exit 1; }
  }

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/.lake/packages/extdep/lean-toolchain"
  cat > "$ws/.lake/packages/extdep/lakefile.toml" <<'TOML'
name = "extdep"
defaultTargets = ["ExtDep"]
[[lean_lib]]
name = "ExtDep"
TOML
  cat > "$ws/.lake/packages/extdep/ExtDep/WarnA.lean" <<'LEAN'
def extWarnA (unusedA : Nat) : Nat := 0
LEAN
  cat > "$ws/.lake/packages/extdep/ExtDep/CleanB.lean" <<'LEAN'
def extCleanB : Nat := 1
LEAN
  cat > "$ws/.lake/packages/extdep/ExtDep.lean" <<'LEAN'
import ExtDep.WarnA
import ExtDep.CleanB
LEAN
  cat > "$ws/lakefile.toml" <<'TOML'
name = "app"
defaultTargets = ["App"]
[leanOptions]
warningAsError = true
[[require]]
name = "extdep"
path = ".lake/packages/extdep"
[[lean_lib]]
name = "App"
TOML
  cat > "$ws/App/DepWarn.lean" <<'LEAN'
section
set_option warningAsError false
def rootDepWarn (unusedR : Nat) : Nat := 0
end
LEAN
  cat > "$ws/App/UsesA.lean" <<'LEAN'
import ExtDep.WarnA
def usesA : Nat := extWarnA 0
LEAN
  cat > "$ws/App/UsesB.lean" <<'LEAN'
import ExtDep.CleanB
def usesB : Nat := extCleanB
LEAN
  cat > "$ws/App/UsesRootDep.lean" <<'LEAN'
import App.DepWarn
def usesRoot : Nat := rootDepWarn 0
LEAN
  cat > "$ws/App/TargetWarn.lean" <<'LEAN'
import ExtDep.WarnA
def targetWarn (unusedT : Nat) : Nat := extWarnA 0
LEAN
  cat > "$ws/App/UsesBBroken.lean" <<'LEAN'
import ExtDep.CleanB
def brokenB : Nat := noSuchIdentifierInUsesB + extCleanB
LEAN
  cat > "$ws/App.lean" <<'LEAN'
import App.UsesA
import App.UsesB
import App.UsesRootDep
LEAN

  # 1. Prebuild stock `.olean`s, run cold `leap build` (converts ExtDep + packs dependency set) and verify warm replay.
  # Note: unusedVariables message mentions `unusedA` twice (header + `[apply] _unusedA`), so match the header `Variable name \`unusedA\`` (exactly 1 per emission!).
  (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" build App) >/dev/null 2>&1
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build App
  # Warm build (packed dependency set hit from dependency-set.json): ExtDep.WarnA replayed exactly once without failing under root WAE!
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build App.UsesA
  expect_fail_count_eq 1 'Variable name `unusedA`' "$LEAP" build --wfail App.UsesA
  # Unimported dependency kept in dependencies.txt must NOT replay or fail App.UsesB!
  expect_ok_lacks "unusedA" "$LEAP" build App.UsesB
  expect_ok_lacks "unusedA" "$LEAP" build --wfail App.UsesB

  # 2. `leap lean` (LakeSetup) replays transitive imported warnings (packed dep & cached root dep) once and honors `--wfail`,
  #    without promoting upstream warnings under target-only `-DwarningAsError=true`.
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" lean App/UsesA.lean
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" lean -DwarningAsError=true App/UsesA.lean
  expect_fail_count_eq 1 'Variable name `unusedA`' "$LEAP" lean --wfail App/UsesA.lean
  expect_ok_lacks "unusedA" "$LEAP" lean App/UsesB.lean
  expect_ok_has "unusedR" "$LEAP" lean App/UsesRootDep.lean
  expect_ok_has "unusedA" "$LEAP" lean .lake/packages/extdep/ExtDep/WarnA.lean

  # 3. `leap env lean` / `lean` shim (RawLean) match stock `lake env lean`: no upstream dep replay, target own diagnostics still shown.
  expect_ok_lacks "unusedA" "$LEAP" env lean App/UsesA.lean
  expect_ok_lacks "unusedA" "$LEAN" App/UsesA.lean
  expect_ok_lacks "unusedR" "$LEAP" env lean App/UsesRootDep.lean
  expect_ok_lacks "unusedR" "$LEAN" App/UsesRootDep.lean
  # Target own warning in RawLean: shown both cold and warm-cached, promoted by explicit -DwarningAsError=true, no upstream unusedA.
  txt=$(run_in "$LEAP" env lean App/TargetWarn.lean)
  printf '%s\n' "$txt" | grep -qF "unusedT"
  if printf '%s\n' "$txt" | grep -qF "unusedA"; then echo "RawLean leaked upstream unusedA"; exit 1; fi
  txt2=$(run_in "$LEAN" App/TargetWarn.lean)
  printf '%s\n' "$txt2" | grep -qF "unusedT"
  if printf '%s\n' "$txt2" | grep -qF "unusedA"; then echo "RawLean warm leaked upstream unusedA"; exit 1; fi
  expect_fail_has "unusedT" "$LEAP" env lean -DwarningAsError=true App/TargetWarn.lean

  # 4. Warm root-file edit rebuild over packed dependency set still replays ExtDep.WarnA exactly once.
  printf '\ndef usesA2 : Nat := 2\n' >> "$ws/App/UsesA.lean"
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build App.UsesA

  # 4b. Mixed cached/fresh dependency-set miss (ExtDep.CleanB edited while unrelated ExtDep.WarnA stays cached in dependencies.txt):
  #     - `leap build --wfail App.UsesB` succeeds with 0 unusedA leaks;
  #     - `leap env lean App/UsesB.lean` succeeds with 0 unusedA leaks;
  #     - `leap env lean App/UsesBBroken.lean` fails with the target error and 0 unusedA leaks;
  #     - `leap build App.UsesA` replays cached ExtDep.WarnA exactly once.
  printf 'def extCleanB : Nat := 2\n' > "$ws/.lake/packages/extdep/ExtDep/CleanB.lean"
  expect_ok_lacks "unusedA" "$LEAP" build --no-olean --wfail App.UsesB
  printf 'def extCleanB : Nat := 3\n' > "$ws/.lake/packages/extdep/ExtDep/CleanB.lean"
  expect_ok_lacks "unusedA" "$LEAP" env lean App/UsesB.lean
  printf 'def extCleanB : Nat := 4\n' > "$ws/.lake/packages/extdep/ExtDep/CleanB.lean"
  txt_err=""
  rc_err=0
  txt_err=$(run_in "$LEAP" env lean App/UsesBBroken.lean) || rc_err=$?
  [ "$rc_err" -ne 0 ] || { echo "expected UsesBBroken fail got 0"; exit 1; }
  printf '%s\n' "$txt_err" | grep -qF "noSuchIdentifierInUsesB" || { echo "missing target error in UsesBBroken: ${txt_err: -300}"; exit 1; }
  if printf '%s\n' "$txt_err" | grep -qF "unusedA"; then echo "dep-miss raw lean leaked unusedA on UsesBBroken"; exit 1; fi
  printf 'def extCleanB : Nat := 5\n' > "$ws/.lake/packages/extdep/ExtDep/CleanB.lean"
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build --no-olean App.UsesA

  # 5. `--no-olean` (pure Leap source build) packs & replays ExtDep.WarnA exactly once on warm builds too.
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build --no-olean App.UsesA
  expect_ok_count_eq 1 'Variable name `unusedA`' "$LEAP" build --no-olean App.UsesA

  # 6. Fixing the warning in ExtDep/WarnA.lean invalidates Memo and clears warm replay (and `--wfail` passes).
  cat > "$ws/.lake/packages/extdep/ExtDep/WarnA.lean" <<'LEAN'
def extWarnA (_unusedA : Nat) : Nat := 0
LEAN
  expect_ok_lacks "unusedA" "$LEAP" build --no-olean --wfail App.UsesA
  expect_ok_lacks "unusedA" "$LEAP" build --no-olean --wfail App.UsesA

  echo "ok (cold/warm packed dep replay, transitive scoping, --wfail, target-only WAE, raw env lean isolation, root edit, --no-olean, dep edit invalidation)"
) 2>&1
dwr_rc=$?
row dep-warning-replay $(( dwr_rc == 0 )) "$dwr_detail"
rm -rf "$dwr_dir" "$dwr_home"

# Single-file plan isolation (`leap lean FILE` reusing cached default or cross-target plans):
# verifies that `restrict_plan_to_module` strips custom targets and unrelated native libraries,
# and that an executable sharing a `.lean` file with a library under different Lean options never
# hijacks `Workspace.findModuleBySrc?` on either default-plan or cross-target hits.
sfpi_dir="$w/single-file-plan-isolation"
sfpi_home="$w/home-single-file-plan-isolation"
rm -rf "$sfpi_dir" "$sfpi_home"
mkdir -p "$sfpi_dir/bin" "$sfpi_dir/ws" "$sfpi_dir/ws-defexe" "$sfpi_home/.cache/leap/toolchains"
ln -sfn "$BIN" "$sfpi_dir/bin/leap"
ln -sfn "$set" "$sfpi_home/.cache/leap/toolchains/$LEAN_ELAN"
sfpi_detail=$(
  set -euo pipefail
  LEAP="$sfpi_dir/bin/leap"
  run_in() {
    local d=$1; shift
    (cd "$d" && HOME="$sfpi_home" LEAP_DISABLE_DEPENDENCY_CACHE=1 PATH="$TC:$PATH" "$@" 2>&1)
  }

  # 1. Workspace with default custom action, cross-target custom action, unrelated native lib, and exe+lib sharing Shared.lean.
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$sfpi_dir/ws/lean-toolchain"
  cat > "$sfpi_dir/ws/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package sfpi

target auditAction pkg : Unit := do
  Job.async do
    IO.FS.writeFile (pkg.dir / ".audit-ran") "ran\n"
    return ()

target natHook pkg : Unit := do
  Job.async do
    IO.FS.writeFile (pkg.dir / ".native-ran") "ran\n"
    return ()

@[default_target]
lean_lib A

@[default_target]
target defaultAudit pkg : Unit := do
  Job.async do
    IO.FS.writeFile (pkg.dir / ".audit-ran") "ran\n"
    return ()

lean_lib B

lean_lib PureLib

lean_lib NatLib where
  extraDepTargets := #[`natHook]

lean_lib SharedLib where
  roots := #[`Shared]
  leanOptions := #[⟨`pp.all, false⟩]

lean_exe sharedexe where
  root := `Shared
  leanOptions := #[⟨`pp.all, true⟩]
LEAN
  cat > "$sfpi_dir/ws/A.lean" <<'LEAN'
def aVal : Nat := 1
LEAN
  cat > "$sfpi_dir/ws/B.lean" <<'LEAN'
def bVal : Nat := 2
LEAN
  cat > "$sfpi_dir/ws/PureLib.lean" <<'LEAN'
def pureVal : Nat := 3
LEAN
  cat > "$sfpi_dir/ws/NatLib.lean" <<'LEAN'
def natVal : Nat := 4
LEAN
  cat > "$sfpi_dir/ws/Shared.lean" <<'LEAN'
import Lean
open Lean
run_meta do
  logInfo m!"SHARED_PP:{Lean.pp.all.get (← getOptions)}"
def main : IO Unit := pure ()
LEAN

  # 1a. Default-plan hit (`leap build` runs defaultAudit -> `leap lean A.lean` must hit plan and NOT run defaultAudit).
  out=$(run_in "$sfpi_dir/ws" "$LEAP" build) || { echo "default build failed: $out"; exit 1; }
  [ -f "$sfpi_dir/ws/.audit-ran" ] || { echo "expected .audit-ran from default build: $out"; exit 1; }
  rm -f "$sfpi_dir/ws/.audit-ran"
  txt=$(run_in "$sfpi_dir/ws" "$LEAP" lean A.lean) || { echo "leap lean A.lean failed: $txt"; exit 1; }
  printf '%s\n' "$txt" | grep -qF "Using cached workspace plan." || { echo "expected cached plan hit for A.lean: $txt"; exit 1; }
  [ ! -e "$sfpi_dir/ws/.audit-ran" ] || { echo "default-plan leap lean A.lean ran unrelated custom target"; exit 1; }
  out=$(run_in "$sfpi_dir/ws" "$LEAP" lean --reconfigure A.lean) || { echo "reconfigure A.lean failed: $out"; exit 1; }
  [ ! -e "$sfpi_dir/ws/.audit-ran" ] || { echo "fresh leap lean --reconfigure A.lean ran custom target"; exit 1; }

  # 1b. Cross-target plan hit (`leap build B auditAction` -> `leap lean B.lean` must hit plan and NOT run auditAction).
  out=$(run_in "$sfpi_dir/ws" "$LEAP" build B auditAction) || { echo "build B auditAction failed: $out"; exit 1; }
  [ -f "$sfpi_dir/ws/.audit-ran" ] || { echo "expected .audit-ran from B auditAction: $out"; exit 1; }
  rm -f "$sfpi_dir/ws/.audit-ran"
  txt=$(run_in "$sfpi_dir/ws" "$LEAP" lean B.lean) || { echo "leap lean B.lean failed: $txt"; exit 1; }
  printf '%s\n' "$txt" | grep -qF "Using cached workspace plan." || { echo "expected cached cross-target plan hit for B.lean: $txt"; exit 1; }
  [ ! -e "$sfpi_dir/ws/.audit-ran" ] || { echo "cross-target leap lean B.lean ran unrelated custom target"; exit 1; }

  # 1c. Unrelated native library (`leap build NatLib PureLib` -> `leap lean PureLib.lean` must NOT trigger natHook).
  out=$(run_in "$sfpi_dir/ws" "$LEAP" build NatLib PureLib) || { echo "build NatLib PureLib failed: $out"; exit 1; }
  [ -f "$sfpi_dir/ws/.native-ran" ] || { echo "expected .native-ran from NatLib PureLib: $out"; exit 1; }
  rm -f "$sfpi_dir/ws/.native-ran"
  rm -rf "$sfpi_dir/ws/.lake/leap/natives-check"
  txt=$(run_in "$sfpi_dir/ws" "$LEAP" lean PureLib.lean) || { echo "leap lean PureLib.lean failed: $txt"; exit 1; }
  printf '%s\n' "$txt" | grep -qF "Using cached workspace plan." || { echo "expected cached plan hit for PureLib.lean: $txt"; exit 1; }
  [ ! -e "$sfpi_dir/ws/.native-ran" ] || { echo "leap lean PureLib.lean triggered unrelated NatLib native hook"; exit 1; }
  # Needed native library (`leap lean NatLib.lean`) STILL runs its own native hook when natives-check is absent.
  out=$(run_in "$sfpi_dir/ws" "$LEAP" lean NatLib.lean) || { echo "leap lean NatLib.lean failed: $out"; exit 1; }
  [ -f "$sfpi_dir/ws/.native-ran" ] || { echo "expected .native-ran for NatLib.lean: $out"; exit 1; }

  # 1d. Exe + library sharing Shared.lean with different options (cross-target plan from `leap build sharedexe`).
  exe_txt=$(run_in "$sfpi_dir/ws" "$LEAP" build sharedexe) || { echo "build sharedexe failed: $exe_txt"; exit 1; }
  printf '%s\n' "$exe_txt" | grep -qF "SHARED_PP:true" || { echo "expected SHARED_PP:true for sharedexe: $exe_txt"; exit 1; }
  fresh_txt=$(run_in "$sfpi_dir/ws" "$LEAP" lean --reconfigure Shared.lean) || { echo "fresh Shared.lean failed: $fresh_txt"; exit 1; }
  printf '%s\n' "$fresh_txt" | grep -qF "SHARED_PP:false" || { echo "expected SHARED_PP:false on fresh Shared.lean: $fresh_txt"; exit 1; }
  # Remove [file_spec] entry so only sharedexe's cross-target plan exists, then verify `leap lean Shared.lean` does NOT hijack sharedexe's options.
  rm -rf "$sfpi_dir/ws/.lake/leap/plans"
  out=$(run_in "$sfpi_dir/ws" "$LEAP" build sharedexe) || { echo "build sharedexe (2) failed: $out"; exit 1; }
  lean_txt=$(run_in "$sfpi_dir/ws" "$LEAP" lean Shared.lean) || { echo "leap lean Shared.lean failed: $lean_txt"; exit 1; }
  printf '%s\n' "$lean_txt" | grep -qF "SHARED_PP:false" || { echo "cross-target sharedexe hijacked leap lean Shared.lean: $lean_txt"; exit 1; }
  # Second run hits the exact [file_spec] plan cache and preserves SHARED_PP:false.
  lean_txt2=$(run_in "$sfpi_dir/ws" "$LEAP" lean Shared.lean) || { echo "repeat Shared.lean failed: $lean_txt2"; exit 1; }
  printf '%s\n' "$lean_txt2" | grep -qF "Using cached workspace plan." || { echo "expected cached [file_spec] hit on repeat Shared.lean: $lean_txt2"; exit 1; }
  printf '%s\n' "$lean_txt2" | grep -qF "SHARED_PP:false" || { echo "repeat leap lean Shared.lean lost SHARED_PP:false: $lean_txt2"; exit 1; }

  # 2. Default-target executable sharing Shared.lean with a library under different options (default-plan hit path).
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$sfpi_dir/ws-defexe/lean-toolchain"
  cat > "$sfpi_dir/ws-defexe/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package defexe

lean_lib SharedLib where
  roots := #[`Shared]
  leanOptions := #[⟨`pp.all, false⟩]

@[default_target]
lean_exe sharedexe where
  root := `Shared
  leanOptions := #[⟨`pp.all, true⟩]
LEAN
  cp "$sfpi_dir/ws/Shared.lean" "$sfpi_dir/ws-defexe/Shared.lean"
  def_txt=$(run_in "$sfpi_dir/ws-defexe" "$LEAP" build)
  printf '%s\n' "$def_txt" | grep -qF "SHARED_PP:true" || { echo "expected SHARED_PP:true for default sharedexe: $def_txt"; exit 1; }
  stock_txt=$(cd "$sfpi_dir/ws-defexe" && HOME="$sfpi_home" PATH="$TC:$PATH" "$TC/lake" lean Shared.lean 2>&1)
  printf '%s\n' "$stock_txt" | grep -qF "SHARED_PP:false" || { echo "expected stock lake lean SHARED_PP:false: $stock_txt"; exit 1; }
  def_lean_txt=$(run_in "$sfpi_dir/ws-defexe" "$LEAP" lean Shared.lean)
  printf '%s\n' "$def_lean_txt" | grep -qF "SHARED_PP:false" || { echo "default-plan sharedexe hijacked leap lean Shared.lean: $def_lean_txt"; exit 1; }

  echo "ok (default/cross-target custom action isolation, unrelated native drop, shared exe/lib option parity vs fresh and stock)"
) 2>&1
sfpi_rc=$?
row single-file-plan-isolation $(( sfpi_rc == 0 )) "$sfpi_detail"
rm -rf "$sfpi_dir" "$sfpi_home"

# metadata-cache-invalidation: `System.FilePath.pathExists`/`metadata` on regular files must invalidate `UserCache`,
# `dependency_set`, and warm importers on deletion/restoration/creation while preserving warm cache reuse when
# unchanged; directory `metadata`/`isDir` and `readDir` observations fail closed so mutations never serve stale hits.
meta_dir="$w/meta-cache-ws"
meta_home="$w/home-meta-cache"
mkdir -p "$meta_dir/ws/App" "$meta_dir/ws/.lake/packages/optdep/OptDep" "$meta_dir/ws-absent/Abs" "$meta_home/.cache/leap/toolchains"
ln -sfn "$set" "$meta_home/.cache/leap/toolchains/$LEAN_ELAN"
meta_detail=$(
  set -euo pipefail
  LEAP_META_BIN="$meta_dir/bin"
  mkdir -p "$LEAP_META_BIN"
  ln -sf "$BIN" "$LEAP_META_BIN/leap"
  LEAP="$LEAP_META_BIN/leap"
  run_m() {
    local d=$1; shift
    (cd "$d" && HOME="$meta_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$meta_dir/ws/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$meta_dir/ws/.lake/packages/optdep/lean-toolchain"
  cat > "$meta_dir/ws/.lake/packages/optdep/lakefile.toml" <<'TOML'
name = "optdep"
defaultTargets = ["OptDep"]
[[lean_lib]]
name = "OptDep"
TOML
  cat > "$meta_dir/ws/.lake/packages/optdep/OptDep/Probe.lean" <<'LEAN'
import Lean
namespace OptDep
open Lean Elab Term
elab "dep_opt!" : term => do
  return mkConst (if ← ("opt.txt" : System.FilePath).pathExists then ``Bool.true else ``Bool.false)
def hasOpt : Bool := dep_opt!
end OptDep
LEAN
  cat > "$meta_dir/ws/lakefile.toml" <<'TOML'
name = "app"
defaultTargets = ["App"]
[[require]]
name = "optdep"
path = ".lake/packages/optdep"
[[lean_lib]]
name = "App"
TOML
  cat > "$meta_dir/ws/App/LocalProbe.lean" <<'LEAN'
import Lean
namespace App
open Lean Elab Term
elab "local_opt!" : term => do
  return mkConst (if ← ("local.txt" : System.FilePath).pathExists then ``Bool.true else ``Bool.false)
def hasLocal : Bool := local_opt!
run_meta do logInfo m!"LOCAL_OPT={hasLocal}"
end App
LEAN
  cat > "$meta_dir/ws/App/UseLocal.lean" <<'LEAN'
import App.LocalProbe
import Lean
open Lean
run_meta do logInfo m!"USE_LOCAL={App.hasLocal}"
LEAN
  cat > "$meta_dir/ws/App/UseDep.lean" <<'LEAN'
import OptDep.Probe
import Lean
open Lean
run_meta do logInfo m!"USE_DEP={OptDep.hasOpt}"
LEAN
  cat > "$meta_dir/ws/App/DirProbe.lean" <<'LEAN'
import Lean
open Lean Elab Term
elab "dir_opt!" : term => do
  return mkConst (if ← ("optdir" : System.FilePath).isDir then ``Bool.true else ``Bool.false)
def hasDir : Bool := dir_opt!
run_meta do logInfo m!"DIR_OPT={hasDir}"
LEAN
  cat > "$meta_dir/ws/App/ListProbe.lean" <<'LEAN'
import Lean
open Lean Elab Term
elab "list_n!" : term => do
  let es ← ("listdir" : System.FilePath).readDir
  return mkNatLit es.size
def listN : Nat := list_n!
run_meta do logInfo m!"LIST_N={listN}"
LEAN

  # 1. Existing -> warm hit (positive cache reuse) -> deleted -> warm hit -> restored -> warm hit
  printf 'hello\n' > "$meta_dir/ws/opt.txt"
  printf 'world\n' > "$meta_dir/ws/local.txt"
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "LOCAL_OPT=true"
  printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  printf '%s\n' "$t" | grep -qF "USE_DEP=true"
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  printf '%s\n' "$t" | grep -qF "USE_DEP=true"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseLocal.lean); printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseDep.lean); printf '%s\n' "$t" | grep -qF "USE_DEP=true"

  rm -f "$meta_dir/ws/opt.txt" "$meta_dir/ws/local.txt"
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "LOCAL_OPT=false"
  printf '%s\n' "$t" | grep -qF "USE_LOCAL=false"
  printf '%s\n' "$t" | grep -qF "USE_DEP=false"
  ! printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  ! printf '%s\n' "$t" | grep -qF "USE_DEP=true"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseLocal.lean); printf '%s\n' "$t" | grep -qF "USE_LOCAL=false"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseDep.lean); printf '%s\n' "$t" | grep -qF "USE_DEP=false"
  # Warm reuse while absent
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  printf '%s\n' "$t" | grep -qF "USE_LOCAL=false"
  printf '%s\n' "$t" | grep -qF "USE_DEP=false"

  # Restore files -> invalidates absent entries -> warm reuse after restore
  printf 'hello\n' > "$meta_dir/ws/opt.txt"
  printf 'world\n' > "$meta_dir/ws/local.txt"
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "LOCAL_OPT=true"
  printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  printf '%s\n' "$t" | grep -qF "USE_DEP=true"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseLocal.lean); printf '%s\n' "$t" | grep -qF "USE_LOCAL=true"
  t=$(  run_m "$meta_dir/ws" "$LEAP" lean App/UseDep.lean); printf '%s\n' "$t" | grep -qF "USE_DEP=true"
  t=$(run_m "$meta_dir/ws" "$LEAP" build App.UseLocal App.UseDep)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"

  # 2. Cold absent -> warm absent hit -> created -> warm present hit
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$meta_dir/ws-absent/lean-toolchain"
  cat > "$meta_dir/ws-absent/lakefile.toml" <<'TOML'
name = "abs"
defaultTargets = ["Abs"]
[[lean_lib]]
name = "Abs"
TOML
  cat > "$meta_dir/ws-absent/Abs/Flag.lean" <<'LEAN'
import Lean
open Lean Elab Term
elab "flag_opt!" : term => do
  return mkConst (if ← ("flag.txt" : System.FilePath).pathExists then ``Bool.true else ``Bool.false)
def hasFlag : Bool := flag_opt!
run_meta do logInfo m!"FLAG={hasFlag}"
LEAN
  t=$(  run_m "$meta_dir/ws-absent" "$LEAP" build Abs.Flag); printf '%s\n' "$t" | grep -qF "FLAG=false"
  t=$(run_m "$meta_dir/ws-absent" "$LEAP" build Abs.Flag)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  printf '%s\n' "$t" | grep -qF "FLAG=false"
  printf 'on\n' > "$meta_dir/ws-absent/flag.txt"
  t=$(run_m "$meta_dir/ws-absent" "$LEAP" build Abs.Flag)
  printf '%s\n' "$t" | grep -qF "FLAG=true"
  ! printf '%s\n' "$t" | grep -qF "FLAG=false"
  t=$(run_m "$meta_dir/ws-absent" "$LEAP" build Abs.Flag)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  printf '%s\n' "$t" | grep -qF "FLAG=true"

  # 3. Directory `isDir` and `readDir` fail closed (never serve stale hits)
  mkdir -p "$meta_dir/ws/optdir" "$meta_dir/ws/listdir"
  touch "$meta_dir/ws/listdir/a"
  t=$(  run_m "$meta_dir/ws" "$LEAP" build App.DirProbe); printf '%s\n' "$t" | grep -qF "DIR_OPT=true"
  rmdir "$meta_dir/ws/optdir"
  t=$(  run_m "$meta_dir/ws" "$LEAP" build App.DirProbe); printf '%s\n' "$t" | grep -qF "DIR_OPT=false"
  t=$(  run_m "$meta_dir/ws" "$LEAP" build App.ListProbe); printf '%s\n' "$t" | grep -qF "LIST_N=1"
  touch "$meta_dir/ws/listdir/b"
  t=$(  run_m "$meta_dir/ws" "$LEAP" build App.ListProbe); printf '%s\n' "$t" | grep -qF "LIST_N=2"

  echo "ok (existing->deleted->restored, absent->created, warm importers & reuse controls, dir/readDir fail-closed)"
) 2>&1
meta_rc=$?
row metadata-cache-invalidation $(( meta_rc == 0 )) "$meta_detail"
rm -rf "$meta_dir" "$meta_home"

# lake-target-facets: support Lake `:facet` target specs on clean & warm builds, verify built artifacts and
# consumers, preserve filenames/paths containing colons, and report clear diagnostics on invalid/unsupported facets.
facet_dir="$w/facets-ws"
facet_home="$w/home-facets"
mkdir -p "$facet_dir/ws/App" "$facet_dir/ws/src:v1" "$facet_dir/ws/dir:colon" "$facet_home/.cache/leap/toolchains"
ln -sfn "$set" "$facet_home/.cache/leap/toolchains/$LEAN_ELAN"
facet_detail=$(
  set -euo pipefail
  FACET_BIN="$facet_dir/bin"
  mkdir -p "$FACET_BIN"
  ln -sf "$BIN" "$FACET_BIN/leap"
  LEAP="$FACET_BIN/leap"
  run_f() {
    local d=$1; shift
    (cd "$d" && HOME="$facet_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  expect_f_fail() {
    local d=$1 needle=$2; shift 2
    local txt rc
    set +e
    txt=$(run_f "$d" "$@")
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
      echo "expected failure ($needle) for: $*"
      printf '%s\n' "$txt"
      return 1
    fi
    if ! printf '%s\n' "$txt" | grep -qF "$needle"; then
      echo "missing '$needle' in failure output for: $*"
      printf '%s\n' "$txt"
      return 1
    fi
  }

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$facet_dir/ws/lean-toolchain"
  cat > "$facet_dir/ws/lakefile.toml" <<'TOML'
name = "app"
defaultTargets = ["App"]

[[lean_lib]]
name = "App"

[[lean_lib]]
name = "ColonMod"
srcDir = "src:v1"

[[lean_exe]]
name = "myexe"
root = "App.Main"
TOML
  cat > "$facet_dir/ws/App/Helper.lean" <<'LEAN'
namespace App
def helperVal : Nat := 42
end App
LEAN
  cat > "$facet_dir/ws/App/Main.lean" <<'LEAN'
import App.Helper
def main : IO Unit := IO.println s!"MYEXE_OK={App.helperVal}"
LEAN
  cat > "$facet_dir/ws/App/Consumer.lean" <<'LEAN'
import App.Main
#eval IO.println s!"CONSUMER_OK={App.helperVal}"
LEAN
  cat > "$facet_dir/ws/App.lean" <<'LEAN'
import App.Main
import App.Consumer
LEAN
  cat > "$facet_dir/ws/src:v1/ColonMod.lean" <<'LEAN'
def colonVal : Nat := 7
#eval IO.println s!"COLON_MOD_OK={colonVal}"
LEAN
  cat > "$facet_dir/ws/dir:colon/Scratch.lean" <<'LEAN'
#eval IO.println "SCRATCH_COLON_OK"
LEAN

  # 1. Clean build via module `:olean` facet, then verify warm reuse & downstream consumer
  run_f "$facet_dir/ws" "$LEAP" build App.Main:olean >/dev/null
  t=$(run_f "$facet_dir/ws" "$LEAP" build App.Main)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  t=$(run_f "$facet_dir/ws" "$LEAP" build App.Main:olean)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  t=$(  run_f "$facet_dir/ws" "$LEAP" lean App/Consumer.lean); printf '%s\n' "$t" | grep -qF "CONSUMER_OK=42"

  # 2. Other supported module, library, and executable facet forms (clean + warm)
  run_f "$facet_dir/ws" "$LEAP" build +App.Main:olean >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build App.Main:leanArts >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build App/Main.lean:olean >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build App.Main: >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build @app/App.Main:olean >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build app/+App.Main:olean >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build App:default >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build App:leanArts >/dev/null
  run_f "$facet_dir/ws" "$LEAP" build myexe:exe >/dev/null
  [ -x "$facet_dir/ws/.lake/build/bin/myexe" ]
  t=$(  HOME="$facet_home" "$facet_dir/ws/.lake/build/bin/myexe"); printf '%s\n' "$t" | grep -qF "MYEXE_OK=42"
  rm -f "$facet_dir/ws/.lake/build/bin/myexe"
  run_f "$facet_dir/ws" "$LEAP" build myexe:default >/dev/null
  [ -x "$facet_dir/ws/.lake/build/bin/myexe" ]
  t=$(  HOME="$facet_home" "$facet_dir/ws/.lake/build/bin/myexe"); printf '%s\n' "$t" | grep -qF "MYEXE_OK=42"

  # 3. Filenames/paths containing colons (declared module, declared module + facet, and scratch file)
  t=$(  run_f "$facet_dir/ws" "$LEAP" build src:v1/ColonMod.lean); printf '%s\n' "$t" | grep -qF "COLON_MOD_OK=7"
  t=$(run_f "$facet_dir/ws" "$LEAP" build src:v1/ColonMod.lean:olean)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  t=$(  run_f "$facet_dir/ws" "$LEAP" lean dir:colon/Scratch.lean); printf '%s\n' "$t" | grep -qF "SCRATCH_COLON_OK"

  # 4. Unknown, non-buildable, unsupported, and malformed facet diagnostics
  expect_f_fail "$facet_dir/ws" "unknown module facet" "$LEAP" build App.Main:default
  expect_f_fail "$facet_dir/ws" "unknown module facet" "$LEAP" build App.Main:bogus
  expect_f_fail "$facet_dir/ws" "unknown lean_lib facet" "$LEAP" build App:olean
  expect_f_fail "$facet_dir/ws" "unknown lean_exe facet" "$LEAP" build myexe:olean
  expect_f_fail "$facet_dir/ws" "unknown package facet" "$LEAP" build @app:default
  expect_f_fail "$facet_dir/ws" "is not a build target" "$LEAP" build App.Main:imports
  expect_f_fail "$facet_dir/ws" "is not a build target" "$LEAP" build App:modules
  expect_f_fail "$facet_dir/ws" "unsupported module facet" "$LEAP" build App.Main:c
  expect_f_fail "$facet_dir/ws" "unsupported module facet" "$LEAP" build App.Main:o
  expect_f_fail "$facet_dir/ws" "unsupported lean_lib facet" "$LEAP" build App:static
  expect_f_fail "$facet_dir/ws" "unsupported lean_lib facet" "$LEAP" build App:shared
  expect_f_fail "$facet_dir/ws" "invalid target specifier" "$LEAP" build App.Main:a:b

  echo "ok (module/lib/exe facets clean+warm, artifact consumers, colon paths, invalid/non-buildable/unsupported diagnostics)"
) 2>&1
facet_rc=$?
row lake-target-facets $(( facet_rc == 0 )) "$facet_detail"
rm -rf "$facet_dir" "$facet_home"

# olean-limits: stock .olean conversion respects each module's effective maxHeartbeats and maxRecDepth
# (preserving explicit 0 = unlimited), rejects refusals atomically without partial commits or option leakage,
# recovers cleanly via source retry (or typed failure in --olean-only), and routes post-commit failures through
# clean-process recovery (or clean failure without in-process retry when unsupervised) with zero stale cache.
ol_dir=$w/olean-limits
ol_home=$w/home-olean-limits
rm -rf "$ol_dir" "$ol_home"
mkdir -p "$ol_dir" "$ol_home"
ol_detail=$(
  set -euo pipefail
  python3 - "$BIN" "$TC" "$set" "$LEAN_ELAN" "$LEAN_TOOLCHAIN" "$ol_dir" "$ol_home" <<'PY'
import json, os, shutil, subprocess as sp, sys
from pathlib import Path

BIN = Path(sys.argv[1])
TC_BIN = Path(sys.argv[2])
TC_SET = Path(sys.argv[3])
ELAN_NAME = sys.argv[4]
TOOLCHAIN = sys.argv[5]
tmp = Path(sys.argv[6])
home = Path(sys.argv[7])

bindir = tmp / "bin"
bindir.mkdir(parents=True, exist_ok=True)
(bindir / "leap").symlink_to(BIN)
(home / ".cache/leap/toolchains").mkdir(parents=True, exist_ok=True)
(home / ".cache/leap/toolchains" / ELAN_NAME).symlink_to(TC_SET)
if (Path.home() / ".elan").exists() and not (home / ".elan").exists():
    (home / ".elan").symlink_to(Path.home() / ".elan")
for sub in ("native", "prepared", "image-hashes"):
    src = Path.home() / ".cache/leap" / sub
    dst = home / ".cache/leap" / sub
    if src.exists() and not dst.exists():
        dst.symlink_to(src)

ws = tmp / "ws"
for d in ("ZeroLim", "DefaultLim", "TightHb", "TightDepth"):
    (ws / d).mkdir(parents=True, exist_ok=True)
(ws / "lean-toolchain").write_text(TOOLCHAIN + "\n")
(ws / "lakefile.lean").write_text("""import Lake
open Lake DSL

package oleanlim

lean_lib ZeroLim where
  leanOptions := #[⟨`maxHeartbeats, 0⟩]

lean_lib DefaultLim

lean_lib TightHb where
  leanOptions := #[⟨`maxHeartbeats, 10⟩]

lean_lib TightDepth where
  leanOptions := #[⟨`maxRecDepth, 32⟩]
""")

def deep_succ(n: int) -> str:
    return "Nat.succ (" * n + "Nat.zero" + ")" * n

(ws / "DefaultLim/Heavy.lean").write_text("""def work : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k =>
    match work n (k + k) with
    | true => work n (k + k + 1)
    | false => false

theorem heavy : work 12 1 = true := rfl
""")
(ws / "ZeroLim/Heavy.lean").write_text("""import DefaultLim.Heavy

theorem zeroHeavy : work 12 1 = true := rfl
""")
(ws / "DefaultLim/Consumer.lean").write_text("""import DefaultLim.Heavy
import ZeroLim.Heavy
def consumerOk : Nat := 1
""")
(ws / "TightHb/Recover.lean").write_text("""import DefaultLim.Heavy

set_option maxHeartbeats 200000 in
theorem tightHeavy : work 12 1 = true := rfl
""")
(ws / "TightHb/OkAfter.lean").write_text("def okAfter : Nat := 42\n")
(ws / "TightDepth/Recover.lean").write_text(f"""set_option maxRecDepth 2048 in
def deep : Nat := {deep_succ(600)}
""")

base_env = os.environ.copy()
base_env["HOME"] = str(home)
base_env["PATH"] = f"{TC_BIN}:{base_env['PATH']}"
base_env["LEAP_CACHE_URL"] = "http://127.0.0.1:9"

sp.run(
    [
        str(TC_BIN / "lake"), "build",
        "ZeroLim.Heavy", "DefaultLim.Heavy", "DefaultLim.Consumer",
        "TightHb.Recover", "TightHb.OkAfter", "TightDepth.Recover",
    ],
    cwd=ws, env=base_env, check=True, stdout=sp.PIPE, stderr=sp.STDOUT,
)

def read_rows(status_path: Path):
    rows = {}
    if status_path.exists():
        for line in status_path.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                rows[r["module"]] = r
    return rows

def run_leap(args, expect_ok=True, extra_env=None):
    env = base_env.copy()
    if extra_env:
        env.update(extra_env)
    p = sp.run([str(bindir / "leap")] + args, cwd=ws, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if expect_ok and p.returncode != 0:
        raise RuntimeError(f"leap {args} failed ({p.returncode}):\n{p.stdout}")
    if not expect_ok and p.returncode == 0:
        raise RuntimeError(f"leap {args} unexpectedly succeeded:\n{p.stdout}")
    return p.returncode, p.stdout, read_rows(ws / ".lake/leap/build/status.jsonl")

def wipe_user_modules():
    for sub in ("artifacts", "index", "modules"):
        d = home / ".cache/leap" / sub
        if d.exists():
            shutil.rmtree(d)

# 1. Explicit zero (maxHeartbeats=0) and default limits convert cleanly from stock .olean.
_, _, rows = run_leap(["build", "--no-ansi", "--olean-only", "ZeroLim.Heavy", "DefaultLim.Heavy"])
assert rows["ZeroLim.Heavy"]["status"] == "built" and rows["ZeroLim.Heavy"].get("olean") is True, rows["ZeroLim.Heavy"]
assert rows["DefaultLim.Heavy"]["status"] == "built" and rows["DefaultLim.Heavy"].get("olean") is True, rows["DefaultLim.Heavy"]

# 2. Heartbeat refusal in --olean-only: typed kind=timeout, sibling OkAfter succeeds on same --jobs 1 worker,
#    and zero cache pollution for the refused module.
_, out, rows = run_leap(["build", "--no-ansi", "--olean-only", "--jobs", "1", "TightHb.Recover", "TightHb.OkAfter"], expect_ok=False)
r = rows["TightHb.Recover"]
assert r["status"] == "failed" and r["stage"] == "olean" and r["kind"] == "timeout", r
assert "kernel check refused stock .olean (timeout)" in r["reason"], r
assert "kernel check refused stock .olean (timeout)" in out, out
assert rows["TightHb.OkAfter"]["status"] == "built" and rows["TightHb.OkAfter"].get("olean") is True, rows["TightHb.OkAfter"]
_, _, rows2 = run_leap(["build", "--no-ansi", "--olean-only", "TightHb.Recover"], expect_ok=False)
assert rows2["TightHb.Recover"]["status"] == "failed" and rows2["TightHb.Recover"]["kind"] == "timeout", rows2

# 3. Heartbeat refusal -> source retry with local set_option succeeds, cold -> warm source cache.
_, _, rows = run_leap(["build", "--no-ansi", "TightHb.Recover"])
r = rows["TightHb.Recover"]
assert r["status"] == "built" and not r.get("olean") and not r.get("cached"), r
_, _, rows_w = run_leap(["build", "--no-ansi", "TightHb.Recover"])
rw = rows_w["TightHb.Recover"]
assert rw["status"] == "built" and rw.get("cached") is True and not rw.get("olean"), rw

# 4. maxRecDepth refusal typed in --olean-only -> source retry with local set_option succeeds.
_, _, rows = run_leap(["build", "--no-ansi", "--olean-only", "TightDepth.Recover"], expect_ok=False)
r = rows["TightDepth.Recover"]
assert r["status"] == "failed" and r["stage"] == "olean" and r["kind"] == "maxRecDepth", r
_, _, rows = run_leap(["build", "--no-ansi", "TightDepth.Recover"])
r = rows["TightDepth.Recover"]
assert r["status"] == "built" and not r.get("olean") and not r.get("cached"), r
_, _, rows_w = run_leap(["build", "--no-ansi", "TightDepth.Recover"])
assert rows_w["TightDepth.Recover"].get("cached") is True and not rows_w["TightDepth.Recover"].get("olean"), rows_w

# 5. Zero option leakage from CLI target -D or earlier module on same --jobs 1 worker.
wipe_user_modules()
_, _, rows = run_leap(["lean", "DefaultLim/Consumer.lean", "--", "-DmaxHeartbeats=10", "-DmaxRecDepth=32"])
assert rows["DefaultLim.Heavy"]["status"] == "built" and rows["DefaultLim.Heavy"].get("olean") is True, rows["DefaultLim.Heavy"]
assert rows["ZeroLim.Heavy"]["status"] == "built" and rows["ZeroLim.Heavy"].get("olean") is True, rows["ZeroLim.Heavy"]
assert rows["DefaultLim.Consumer"]["status"] == "built", rows["DefaultLim.Consumer"]
wipe_user_modules()
_, _, rows = run_leap(["build", "--no-ansi", "--jobs", "1", "TightHb.Recover", "DefaultLim.Heavy"])
assert rows["TightHb.Recover"]["status"] == "built" and not rows["TightHb.Recover"].get("olean"), rows["TightHb.Recover"]
assert rows["DefaultLim.Heavy"]["status"] == "built" and rows["DefaultLim.Heavy"].get("olean") is True, rows["DefaultLim.Heavy"]

# 6. Post-commit failure (`install_stand_in_entries` after `kernel.commit_module` + `store_artifact`):
# 6a. Supervised normal mode -> Phase::Olean clean-process recovery -> source build succeeds, sibling converts,
#     zero stale stand-in cache (warm rebuild hits clean source cache).
wipe_user_modules()
_, out, rows = run_leap(
    ["build", "--no-ansi", "--jobs", "1", "DefaultLim.Heavy", "ZeroLim.Heavy"],
    extra_env={"LEAP_TEST_OLEAN_FAULT": "post-commit-entries:DefaultLim.Heavy"},
)
assert rows["DefaultLim.Heavy"]["status"] == "built" and not rows["DefaultLim.Heavy"].get("olean"), rows["DefaultLim.Heavy"]
assert rows["ZeroLim.Heavy"]["status"] == "built" and rows["ZeroLim.Heavy"].get("olean") is True, rows["ZeroLim.Heavy"]
_, _, rows_w = run_leap(["build", "--no-ansi", "DefaultLim.Heavy"])
assert rows_w["DefaultLim.Heavy"]["status"] == "built" and rows_w["DefaultLim.Heavy"].get("cached") is True and not rows_w["DefaultLim.Heavy"].get("olean"), rows_w["DefaultLim.Heavy"]

# 6b. Supervised --olean-only mode -> fails cleanly, sibling converts, zero stale cache (unfaulted retry converts).
wipe_user_modules()
_, _, rows = run_leap(
    ["build", "--no-ansi", "--olean-only", "--jobs", "1", "DefaultLim.Heavy", "TightHb.OkAfter"],
    expect_ok=False,
    extra_env={"LEAP_TEST_OLEAN_FAULT": "post-commit-entries:DefaultLim.Heavy"},
)
assert rows["DefaultLim.Heavy"]["status"] == "failed" and rows["DefaultLim.Heavy"]["stage"] == "olean", rows["DefaultLim.Heavy"]
assert rows["TightHb.OkAfter"]["status"] == "built" and rows["TightHb.OkAfter"].get("olean") is True, rows["TightHb.OkAfter"]
_, _, rows_ok = run_leap(["build", "--no-ansi", "--olean-only", "DefaultLim.Heavy"])
assert rows_ok["DefaultLim.Heavy"]["status"] == "built" and rows_ok["DefaultLim.Heavy"].get("olean") is True and not rows_ok["DefaultLim.Heavy"].get("cached"), rows_ok["DefaultLim.Heavy"]

# 6c. Unsupervised direct `build-worker` mode (no LEAP_BUILD_RECOVERY) with post-commit-store failure:
#     must NOT retry from source in-process; must fail cleanly at stage=olean, poison the worker kernel for
#     any subsequent module on that same unsupervised worker, and write zero user cache.
_, _, _ = run_leap(["build", "--no-ansi", "--olean-only", "DefaultLim.Heavy", "TightHb.OkAfter"])
wipe_user_modules()
plan_path = ws / ".lake/leap/plan.json"
assert plan_path.is_file(), "missing plan.json"
plan_data = json.loads(plan_path.read_text())
for mod in plan_data.get("modules", []):
    if mod.get("name") == "DefaultLim.Heavy":
        mod["olean"] = str(ws / ".lake/build/lib/lean/DefaultLim/Heavy.olean")
    elif mod.get("name") == "TightHb.OkAfter":
        mod["olean"] = str(ws / ".lake/build/lib/lean/TightHb/OkAfter.olean")
u_plan = tmp / "unsupervised-plan.json"
u_plan.write_text(json.dumps(plan_data))
u_env = base_env.copy()
u_env["LEAP_TOOLCHAIN"] = str(TC_SET)
u_env["LEAP_TEST_OLEAN_FAULT"] = "post-commit-store:DefaultLim.Heavy"
u_env.pop("LEAP_BUILD_RECOVERY", None)
u_env.pop("LEAP_BUILD_STRIPE", None)
u_env.pop("LEAP_BUILD_CHECKPOINTS", None)

def direct_build(case, *targets):
    out = tmp / case
    p = sp.run(
        [str(BIN), "build-worker", "--plan", str(u_plan), str(TC_SET), str(out), *targets],
        cwd=ws, env=u_env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT,
    )
    assert p.returncode == 0, f"build-worker crashed:\n{p.stdout}"
    return read_rows(out / "status.jsonl")

def check_retirement(case):
    rows = direct_build(case, "DefaultLim.Heavy", "TightHb.OkAfter")
    failed = rows["DefaultLim.Heavy"]
    assert failed["status"] == "failed" and failed["stage"] == "olean", failed
    assert "injected post-commit-store failure" in failed["reason"], failed
    sibling = rows["TightHb.OkAfter"]
    assert sibling["status"] == "failed" and "kernel tainted" in sibling["reason"], sibling
    assert not sibling.get("cached"), sibling

check_retirement("unsupervised-out")
assert not (home / ".cache/leap/modules").exists() or not any((home / ".cache/leap/modules").rglob("*")), "unsupervised post-commit failure wrote user cache"
assert not (home / ".cache/leap/index").exists() or not any((home / ".cache/leap/index").rglob("*")), "unsupervised post-commit failure wrote user index"

# 6d. Even a warm sibling needs a live kernel to restore its cached section.
direct_build("prime", "TightHb.OkAfter")
hit = direct_build("warm", "TightHb.OkAfter")["TightHb.OkAfter"]
assert hit["status"] == "built" and hit.get("cached"), hit
check_retirement("unsupervised-warm")

print("ok (0/0+default convert, timeout+maxRecDepth typed refusal & source retry, zero option leakage, post-commit supervised recovery & unsupervised fail-closed)")
PY
) 2>&1
ol_rc=$?
row olean-limits $(( ol_rc == 0 )) "$ol_detail"
rm -rf "$ol_dir" "$ol_home"

# legacy-private-parser-import: non-`module` (legacy) files have `globalLevel == .private` and inherit
# parser extensions transitively across non-public `meta import` edges behind `module` imports (cold & warm),
# while `module` files reject non-public transitive syntax unless `import all` is explicit.
lpi_dir="$w/lpi-ws"
lpi_home="$w/home-lpi"
mkdir -p "$lpi_dir/ws/App" "$lpi_home/.cache/leap/toolchains"
ln -sfn "$set" "$lpi_home/.cache/leap/toolchains/$LEAN_ELAN"
lpi_detail=$(
  set -euo pipefail
  LPI_BIN="$lpi_dir/bin"
  mkdir -p "$LPI_BIN"
  ln -sf "$BIN" "$LPI_BIN/leap"
  LEAP="$LPI_BIN/leap"
  run_lpi() {
    (cd "$lpi_dir/ws" && env -u LEAP_TOOLCHAIN -u LEAP_LEAN_PATH -u LEAP_BUILD_CACHE -u LEAN_PATH \
      HOME="$lpi_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$lpi_dir/ws/lean-toolchain"
  cat > "$lpi_dir/ws/lakefile.toml" <<'TOML'
name = "lpi"

[[lean_lib]]
name = "App"
TOML
  cat > "$lpi_dir/ws/App/Derive.lean" <<'LEAN'
module

public meta section
macro "my_custom_cmd " n:ident : command => `(def $n : Nat := 77)
end
LEAN
  cat > "$lpi_dir/ws/App/Mid.lean" <<'LEAN'
module

meta import App.Derive

public section
my_custom_cmd midVal
end
LEAN
  cat > "$lpi_dir/ws/App/LegacyUser.lean" <<'LEAN'
import App.Mid

my_custom_cmd legacyVal

#eval IO.println s!"LEGACY_OK={midVal + legacyVal}"
LEAN
  cat > "$lpi_dir/ws/App/ModNeg.lean" <<'LEAN'
module

import App.Mid

my_custom_cmd modNegVal
LEAN
  cat > "$lpi_dir/ws/App/ModAll.lean" <<'LEAN'
module

import all App.Mid

public section
my_custom_cmd modAllVal
end

#eval IO.println s!"MODALL_OK={modAllVal}"
LEAN

  # 1. Cold build: legacy file sees syntax from `Mid`'s non-public `meta import App.Derive`.
  t=$(run_lpi "$LEAP" build --no-olean App.LegacyUser)
  printf '%s\n' "$t" | grep -qF "LEGACY_OK=154"

  # 2. Warm cache: second build is up to date; editing legacy file rebuilds using cached `Mid`/`Derive`.
  t=$(run_lpi "$LEAP" build --no-olean App.LegacyUser)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"
  printf '\n-- warm edit\n' >> "$lpi_dir/ws/App/LegacyUser.lean"
  t=$(run_lpi "$LEAP" build --no-olean App.LegacyUser)
  printf '%s\n' "$t" | grep -qF "LEGACY_OK=154"

  # 3. Module-mode negative control: `module` without `import all` must NOT see `App.Derive` syntax.
  set +e
  neg_out=$(run_lpi "$LEAP" build --no-olean App.ModNeg)
  neg_rc=$?
  set -e
  [ "$neg_rc" -ne 0 ] || { echo "ModNeg unexpectedly succeeded: $neg_out"; exit 1; }
  printf '%s\n' "$neg_out" | grep -qF "unexpected identifier"

  # 4. Module-mode explicit `import all`: sees `Mid`'s direct private `meta import App.Derive` (cold & warm).
  t=$(run_lpi "$LEAP" build --no-olean App.ModAll)
  printf '%s\n' "$t" | grep -qF "MODALL_OK=77"
  t=$(run_lpi "$LEAP" build --no-olean App.ModAll)
  printf '%s\n' "$t" | grep -qF "Workspace modules up to date"

  echo "ok (legacy transitive private parser import cold+warm, module negative control, explicit import all)"
) 2>&1
lpi_rc=$?
row legacy-private-parser-import $(( lpi_rc == 0 )) "$lpi_detail"
rm -rf "$lpi_dir" "$lpi_home"

# delayed-mvar-let-preserve: two-pass `instantiate_mvars` + raw-goal `revert`/`assert`/`subst`/`rw ... at`
# preserve delayed `syntheticOpaque` MVars across `mkForallFVars` (usedLetOnly := true), emit `FVarAlias`
# info leaves so `linter.unusedVariables` tracks locals across `rw ... at`, and still drop genuinely
# unused `let`s when no delayed MVar references the context (verified identically on stock Lean & Leap).
dml_dir="$w/dml-ws"
dml_home="$w/home-dml"
mkdir -p "$dml_dir/ws/App" "$dml_home/.cache/leap/toolchains"
ln -sfn "$set" "$dml_home/.cache/leap/toolchains/$LEAN_ELAN"
dml_detail=$(
  set -euo pipefail
  DML_BIN="$dml_dir/bin"
  mkdir -p "$DML_BIN"
  ln -sf "$BIN" "$DML_BIN/leap"
  LEAP="$DML_BIN/leap"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dml_dir/ws/lean-toolchain"
  cat > "$dml_dir/ws/lakefile.toml" <<'TOML'
name = "dml"

[[lean_lib]]
name = "App"
TOML
  cat > "$dml_dir/ws/App/Test.lean" <<'LEAN'
import Lean

open Lean Meta Elab Tactic

elab "assert_mkforall_has_let " id:ident " := " want:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let fty ← mkForallFVars lctx.getFVars (← g.getType)
    let mut cur := fty
    let mut found := false
    while cur.isForall || cur.isLet do
      match cur with
      | .forallE n _ b _ =>
        if n == id.getId then found := true
        cur := b
      | .letE n _ _ b _ =>
        if n == id.getId then found := true
        cur := b
      | _ => break
    let expected := want.getId == `true
    if found != expected then
      throwError "mkForallFVars let `{id.getId}` presence mismatch: got {found}, expected {expected}"

-- 1. Delayed syntheticOpaque MVar from `by have := hx; omega` survives `instantiateMVars` inside `have`.
example (xs : List Nat) (hx : 0 < xs.length) (h0 : xs[0] = 0) : xs[0] = 0 := by
  let u : Nat := 123
  have h1 : xs[0]'(by have := hx; omega) = 0 := h0
  assert_mkforall_has_let u := true
  exact h1

-- 2. `rw [h1] at h2` preserves `h1`'s delayed MVar AND emits `FVarAlias` info leaves so `u`
--    used after the rewrite does not trigger a spurious `linter.unusedVariables` warning.
set_option warningAsError true in
set_option linter.unusedVariables true in
example (xs : List Nat) (hx : 0 < xs.length) (h0 : xs[0] = 0) (h2 : xs[0] = 0) :
    xs[0] = 0 ∧ 123 = 123 := by
  let u : Nat := 123
  have h1 : xs[0]'(by have := hx; omega) = 0 := h0
  rw [h1] at h2
  assert_mkforall_has_let u := true
  have _ := h2
  exact ⟨h0, show u = 123 from rfl⟩

-- 3. Negative control: without a delayed MVar, `mkForallFVars` drops genuinely unused `let`.
example (n : Nat) (h : n = n) : n = n := by
  let _unused : Nat := 456
  have h1 : n = n := by exact h
  assert_mkforall_has_let _unused := false
  exact h1
LEAN

  (cd "$dml_dir/ws" && PATH="$TC:$PATH" lake env lean App/Test.lean) >/dev/null
  (cd "$dml_dir/ws" && env -u LEAP_TOOLCHAIN -u LEAP_LEAN_PATH -u LEAP_BUILD_CACHE -u LEAN_PATH \
    HOME="$dml_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$LEAP" build --no-olean App.Test) >/dev/null
  echo "ok (stock+Leap: delayed MVar preserved across have+rw, FVarAlias clean under warningAsError, negative control drops unused let)"
) 2>&1
dml_rc=$?
row delayed-mvar-let-preserve $(( dml_rc == 0 )) "$dml_detail"
rm -rf "$dml_dir" "$dml_home"

# olean-adoption: stock .olean adoption preserves legitimate duplicate realizations (including behind private
# imports, warm cached replay, and downstream public views), declines mismatched/non-Prop adoptions cleanly
# before commit with typed `--olean-only` refusal (`kind == "adoption"`), keeps sibling builds healthy,
# and recovers cleanly via source retry.
oa_dir=$w/olean-adoption
oa_home=$w/home-olean-adoption
rm -rf "$oa_dir" "$oa_home"
mkdir -p "$oa_dir" "$oa_home"
oa_detail=$(
  set -euo pipefail
  python3 - "$BIN" "$TC" "$set" "$LEAN_ELAN" "$LEAN_TOOLCHAIN" "$oa_dir" "$oa_home" <<'PY'
import json, os, shutil, subprocess as sp, sys
from pathlib import Path

BIN = Path(sys.argv[1])
TC_BIN = Path(sys.argv[2])
TC_SET = Path(sys.argv[3])
ELAN_NAME = sys.argv[4]
TOOLCHAIN = sys.argv[5]
tmp = Path(sys.argv[6])
home = Path(sys.argv[7])

bindir = tmp / "bin"
bindir.mkdir(parents=True, exist_ok=True)
(bindir / "leap").symlink_to(BIN)
(home / ".cache/leap/toolchains").mkdir(parents=True, exist_ok=True)
(home / ".cache/leap/toolchains" / ELAN_NAME).symlink_to(TC_SET)
if (Path.home() / ".elan").exists() and not (home / ".elan").exists():
    (home / ".elan").symlink_to(Path.home() / ".elan")
for sub in ("native", "prepared", "image-hashes"):
    src = Path.home() / ".cache/leap" / sub
    dst = home / ".cache/leap" / sub
    if src.exists() and not dst.exists():
        dst.symlink_to(src)

ws = tmp / "ws"
for d in ("Adopt", "Mismatch"):
    (ws / d).mkdir(parents=True, exist_ok=True)
(ws / "lean-toolchain").write_text(TOOLCHAIN + "\n")
(ws / "lakefile.lean").write_text("""import Lake
open Lake DSL

package oleanadopt

lean_lib Adopt
lean_lib Mismatch
""")

# Suite 1: legitimate duplicate realization behind a private import + replay + public view,
# plus well-founded `.induct` realization over a stock-converted `.olean` (both adoption and source build).
(ws / "Adopt/Base.lean").write_text("""module
@[expose] public def adoptF : Nat → Nat
  | 0 => 1
  | n + 1 => adoptF n + 2

@[expose] public def adoptWf : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => adoptWf n + 1
termination_by n => n
""")
(ws / "Adopt/Origin.lean").write_text("""module
public import Adopt.Base
public theorem origin_uses : adoptF 1 = 3 := by simp [adoptF]
public theorem origin_wf (n : Nat) : adoptWf n ≤ n := by
  induction n using adoptWf.induct <;> simp_all [adoptWf] <;> omega
""")
(ws / "Adopt/Mid.lean").write_text("""module
import Adopt.Origin
public import Adopt.Base
public def adoptMidVal : Nat := 7
""")
(ws / "Adopt/Right.lean").write_text("""module
public import Adopt.Mid
public import Adopt.Base
public theorem right_uses : adoptF 2 = 5 := by simp [adoptF]
public theorem right_wf (n : Nat) : adoptWf n ≤ n := by
  induction n using adoptWf.induct <;> simp_all [adoptWf] <;> omega
""")
(ws / "Adopt/Top.lean").write_text("""module
public import Adopt.Right
public theorem top_ok : adoptF 2 = 5 := right_uses
public theorem top_wf (n : Nat) : adoptWf n ≤ n := right_wf n
""")

# Suite 2: non-Prop (Axiom, Axiom) and mismatched Def body behind a private import.
(ws / "Mismatch/Origin.lean").write_text("""module
public axiom dupVal : Nat
@[expose] public def secretDef : Nat := 11
""")
(ws / "Mismatch/Mid.lean").write_text("""module
import Mismatch.Origin
public def misMidVal : Nat := 1
""")
(ws / "Mismatch/BadAxiom.lean").write_text("""module
public import Mismatch.Mid
public axiom dupVal : Nat
""")
(ws / "Mismatch/BadDef.lean").write_text("""module
public import Mismatch.Mid
@[expose] public def secretDef : Nat := 22
""")
(ws / "Mismatch/Sibling.lean").write_text("""module
public import Mismatch.Mid
public def sibOk : Nat := misMidVal + 1
""")

env = os.environ.copy()
env["HOME"] = str(home)
env["PATH"] = f"{bindir}:{TC_BIN}:{env['PATH']}"
if (Path.home() / ".rustup").exists():
    env.setdefault("RUSTUP_HOME", str(Path.home() / ".rustup"))

def run(cmd, *, check=True):
    p = sp.run(cmd, cwd=ws, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if check and p.returncode != 0:
        raise AssertionError(f"cmd failed ({p.returncode}): {cmd}\n{p.stdout}")
    return p

def read_rows(path):
    rows = {}
    if path.exists():
        for line in path.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                rows[r["module"]] = r
    return rows

# Stock Lake builds both suites.
run(["lake", "build", "Adopt.Top", "Mismatch.BadAxiom", "Mismatch.BadDef", "Mismatch.Sibling"])

# 1. Matching duplicate realization behind private import (Leap-built Origin -> stock Right) converts, stores k,
# and replays cleanly.
run(["leap", "build", "--no-olean", "Adopt.Mid"])
p_adopt = run(["leap", "build", "--olean-only", "Adopt.Top"])
rows1 = read_rows(ws / ".lake/leap/build/status.jsonl")
assert rows1.get("Adopt.Right", {}).get("olean") is True, (rows1.get("Adopt.Right"), p_adopt.stdout)
assert rows1.get("Adopt.Top", {}).get("olean") is True, (rows1.get("Adopt.Top"), p_adopt.stdout)
# Warm replay from user cache must pass pre-validation with 0 reconversions.
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_replay = run(["leap", "build", "--olean-only", "Adopt.Top"])
assert "Converting Adopt.Right" not in p_replay.stdout and "Building Adopt.Right" not in p_replay.stdout, p_replay.stdout
# 1b. Stock-converted `Adopt.Base` + `Adopt.Origin` -> stock `Adopt.Right` adopts WF `.induct` cleanly AND a
# downstream source build over stock-converted `Adopt.Base` realizes `adoptWf.induct`.
home_stock_adopt = tmp / "home-stock-adopt"
(home_stock_adopt / ".cache/leap/toolchains").mkdir(parents=True, exist_ok=True)
(home_stock_adopt / ".cache/leap/toolchains" / ELAN_NAME).symlink_to(TC_SET)
if (Path.home() / ".elan").exists() and not (home_stock_adopt / ".elan").exists():
    (home_stock_adopt / ".elan").symlink_to(Path.home() / ".elan")
for sub in ("native", "prepared", "image-hashes"):
    src = Path.home() / ".cache/leap" / sub
    dst = home_stock_adopt / ".cache/leap" / sub
    if src.exists() and not dst.exists():
        dst.symlink_to(src)
env_stock = dict(env, HOME=str(home_stock_adopt))
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_stock_top = sp.run(["leap", "build", "--olean-only", "Adopt.Top"], cwd=ws, env=env_stock, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
assert p_stock_top.returncode == 0, p_stock_top.stdout
rows_st = read_rows(ws / ".lake/leap/build/status.jsonl")
assert rows_st.get("Adopt.Base", {}).get("olean") is True and rows_st.get("Adopt.Right", {}).get("olean") is True, (rows_st, p_stock_top.stdout)
(ws / "Adopt/SourceInd.lean").write_text("""module
public import Adopt.Base
public theorem source_wf (n : Nat) : adoptWf n ≤ n := by
  induction n using adoptWf.induct <;> simp_all [adoptWf] <;> omega
""")
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_src_ind = sp.run(["leap", "build", "Adopt.SourceInd"], cwd=ws, env=env_stock, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
assert p_src_ind.returncode == 0, p_src_ind.stdout
rows_src_ind = read_rows(ws / ".lake/leap/build/status.jsonl")
assert rows_src_ind.get("Adopt.SourceInd", {}).get("status") == "built" and not rows_src_ind.get("Adopt.SourceInd", {}).get("olean"), (rows_src_ind, p_src_ind.stdout)

# 2. Mismatched non-Prop axiom pair & mismatched Def body refuse cleanly before commit with kind == "adoption".
run(["leap", "build", "--no-olean", "Mismatch.Mid"])
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_ax = run(["leap", "build", "--olean-only", "Mismatch.BadAxiom"], check=False)
assert p_ax.returncode != 0, f"non-Prop axiom adoption should fail:\n{p_ax.stdout}"
r_ax = read_rows(ws / ".lake/leap/build/status.jsonl").get("Mismatch.BadAxiom")
assert r_ax is not None and r_ax.get("stage") == "olean" and r_ax.get("kind") == "adoption", (r_ax, p_ax.stdout)

shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_def = run(["leap", "build", "--olean-only", "Mismatch.BadDef"], check=False)
assert p_def.returncode != 0, f"mismatched Def adoption should fail:\n{p_def.stdout}"
r_def = read_rows(ws / ".lake/leap/build/status.jsonl").get("Mismatch.BadDef")
assert r_def is not None and r_def.get("stage") == "olean" and r_def.get("kind") == "adoption", (r_def, p_def.stdout)

# Sibling in the same build succeeds despite BadAxiom refusal (clean pre-commit rollback, zero poisoning).
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_sib = run(["leap", "build", "--olean-only", "Mismatch.BadAxiom", "Mismatch.Sibling"], check=False)
assert p_sib.returncode != 0, p_sib.stdout
rows_sib = read_rows(ws / ".lake/leap/build/status.jsonl")
assert rows_sib.get("Mismatch.BadAxiom", {}).get("kind") == "adoption", rows_sib
assert rows_sib.get("Mismatch.Sibling", {}).get("status") == "built" and rows_sib.get("Mismatch.Sibling", {}).get("olean") is True, (rows_sib, p_sib.stdout)

# 3. Normal `leap build` rolls back the declined stand-in and retries cleanly from source:
# BadAxiom builds cleanly from source, while BadDef fails in the kernel instead of silently adopting Origin's body.
shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_retry_ax = run(["leap", "build", "Mismatch.BadAxiom"])
r_retry_ax = read_rows(ws / ".lake/leap/build/status.jsonl").get("Mismatch.BadAxiom")
assert r_retry_ax is not None and r_retry_ax.get("status") == "built" and not r_retry_ax.get("olean"), (r_retry_ax, p_retry_ax.stdout)
assert "stand-in adoption mismatch for 'dupVal'" in p_retry_ax.stdout, p_retry_ax.stdout

shutil.rmtree(ws / ".lake/leap/build", ignore_errors=True)
p_retry_def = run(["leap", "build", "Mismatch.BadDef"], check=False)
assert p_retry_def.returncode != 0, f"conflicting Def must not succeed from source:\n{p_retry_def.stdout}"
r_retry_def = read_rows(ws / ".lake/leap/build/status.jsonl").get("Mismatch.BadDef")
assert r_retry_def is not None and r_retry_def.get("status") == "failed" and not r_retry_def.get("olean"), (r_retry_def, p_retry_def.stdout)
assert "stand-in adoption mismatch for 'secretDef'" in p_retry_def.stdout, p_retry_def.stdout

print("ok (duplicate realization adopt+replay+view, non-Prop axiom & def mismatch typed refusal + sibling healthy + clean source retry)")
PY
) 2>&1
oa_rc=$?
row olean-adoption $(( oa_rc == 0 )) "$oa_detail"
rm -rf "$oa_dir" "$oa_home"

# sibling-catalog-parity: primed WorkspaceCatalog hits on sibling `.lean` files and seeds `natives-check` inline
# without spawning LakeOptions, and matches `--reconfigure` on relative, `..`, `.`, `//`, `:facet`, and symlink paths.
scp_dir="$w/scp-ws"
scp_home="$w/home-scp"
mkdir -p "$scp_dir/ws/Lib" "$scp_dir/ws/real/deep" "$scp_dir/outside" "$scp_home/.cache/leap/toolchains"
ln -sfn "$set" "$scp_home/.cache/leap/toolchains/$LEAN_ELAN"
scp_detail=$(
  set -euo pipefail
  SCP_BIN="$scp_dir/bin"
  mkdir -p "$SCP_BIN"
  ln -sf "$BIN" "$SCP_BIN/leap"
  LEAP="$SCP_BIN/leap"
  run_scp_in() {
    local d=$1; shift
    (cd "$d" && env -u LEAP_TOOLCHAIN -u LEAP_LEAN_PATH -u LEAP_BUILD_CACHE -u LEAN_PATH \
      HOME="$scp_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  run_scp() { run_scp_in "$scp_dir/ws" "$@"; }

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$scp_dir/ws/lean-toolchain"
  cat > "$scp_dir/ws/lakefile.toml" <<'TOML'
name = "scp"
defaultTargets = ["Lib"]

[[lean_lib]]
name = "Lib"
TOML
  cat > "$scp_dir/ws/Lib/A.lean" <<'LEAN'
namespace Lib
def valA : Nat := 11
end Lib
LEAN
  cat > "$scp_dir/ws/Lib/B.lean" <<'LEAN'
import Lib.A
namespace Lib
def valB : Nat := valA + 22
end Lib
LEAN
  cat > "$scp_dir/outside/Target.lean" <<'LEAN'
namespace Lib
def valSym : Nat := 33
end Lib
LEAN
  ln -s "$scp_dir/ws/real/deep" "$scp_dir/ws/link_dir"
  ln -s "$scp_dir/outside/Target.lean" "$scp_dir/ws/Lib/Sym.lean"
  ln -s "$scp_dir/ws/Lib/A.lean" "$scp_dir/ws/stray_link.lean"
  ln -s "$scp_dir/ws" "$scp_dir/ws_link"

  # 1. Prime workspace catalog with Lib/A.lean, then build sibling Lib/B.lean from cached catalog.
  out_a=$(run_scp "$LEAP" build --no-olean Lib/A.lean)
  printf '%s\n' "$out_a" | grep -qF "Resolving workspace..."
  out_b=$(run_scp "$LEAP" build --no-olean Lib/B.lean)
  printf '%s\n' "$out_b" | grep -qF "Using cached workspace plan."
  if printf '%s\n' "$out_b" | grep -qF "Resolving workspace..."; then
    echo "sibling Lib/B.lean unexpectedly respawned LakeOptions: $out_b"
    exit 1
  fi

  # 2. Symlinked file inside library resolves lexically to `Lib.Sym` (both catalog and --reconfigure).
  out_sym=$(run_scp "$LEAP" build --no-olean Lib/Sym.lean)
  printf '%s\n' "$out_sym" | grep -qF "Using cached workspace plan."
  grep -qF '"target":"Lib.Sym"' "$scp_dir/ws/.lake/leap/plan.json"
  run_scp "$LEAP" build --reconfigure --no-olean Lib/Sym.lean >/dev/null
  grep -qF '"target":"Lib.Sym"' "$scp_dir/ws/.lake/leap/plan.json"

  # 3. External symlinked workspace root resolves to `Lib.B` and matches --reconfigure.
  out_ext=$(run_scp "$LEAP" build --no-olean "$scp_dir/ws_link/Lib/B.lean")
  printf '%s\n' "$out_ext" | grep -qF "Using cached workspace plan."
  grep -qF '"target":"Lib.B"' "$scp_dir/ws/.lake/leap/plan.json"
  run_scp "$LEAP" build --reconfigure --no-olean "$scp_dir/ws_link/Lib/B.lean" >/dev/null
  grep -qF '"target":"Lib.B"' "$scp_dir/ws/.lake/leap/plan.json"

  # 4. Parity check: primed catalog vs --reconfigure must both reject invalid `..`, `.`, stray symlink, and bad facets.
  for spec in \
    "missing/../Lib/B.lean" \
    "link_dir/../Lib/B.lean" \
    "./Lib/./B.lean" \
    "stray_link.lean" \
    "Lib/B.lean:bogus"
  do
    set +e
    c_out=$(run_scp "$LEAP" build --no-olean "$spec")
    c_rc=$?
    r_out=$(run_scp "$LEAP" build --reconfigure --no-olean "$spec")
    r_rc=$?
    set -e
    if [ "$c_rc" -eq 0 ] || [ "$r_rc" -eq 0 ]; then
      echo "expected failure for '$spec' (catalog rc=$c_rc, reconf rc=$r_rc)"
      printf 'catalog:\n%s\nreconf:\n%s\n' "$c_out" "$r_out"
      exit 1
    fi
  done

  # 5. Double-slash path falls back to LakeOptions so primed catalog matches --reconfigure identically.
  out_ds_cat=$(run_scp "$LEAP" build --no-olean "Lib//B.lean")
  printf '%s\n' "$out_ds_cat" | grep -qF "Resolving workspace..."
  plan_ds_cat=$(cat "$scp_dir/ws/.lake/leap/plan.json")
  run_scp "$LEAP" build --reconfigure --no-olean "Lib//B.lean" >/dev/null
  plan_ds_rec=$(cat "$scp_dir/ws/.lake/leap/plan.json")
  if [ "$plan_ds_cat" != "$plan_ds_rec" ]; then
    echo "Lib//B.lean plan mismatch between catalog fallback and --reconfigure"
    exit 1
  fi

  # 6. Valid `:facet` target succeeds cleanly through catalog fallback.
  run_scp "$LEAP" build --no-olean Lib/B.lean:olean >/dev/null

  # 7. Multi-native-library workspace: per-library `natives-check` cache serves subset sibling switches without
  #    respawning LakeOptions, `:facet` fallbacks skip already-verified natives, C edits rebuild only the affected
  #    library and seed `natives-check` inline, and precompiled `.so` count never duplicates across edits/switches.
  nat_ws="$scp_dir/nat-ws"
  mkdir -p "$nat_ws/c" "$nat_ws/NatA" "$nat_ws/NatB" "$nat_ws/App"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$nat_ws/lean-toolchain"
  cat > "$nat_ws/c/shared.c" <<'C'
#include <stdint.h>
uint32_t scp_shared(void) { return 1000 * SCP_FLAG + 1; }
C
  cat > "$nat_ws/c/a.c" <<'C'
#include <stdint.h>
extern uint32_t scp_shared(void);
uint32_t scp_nat_a(uint32_t x) { return x + 10 + scp_shared(); }
C
  cat > "$nat_ws/c/b.c" <<'C'
#include <stdint.h>
extern uint32_t scp_shared(void);
uint32_t scp_nat_b(uint32_t x) { return x + 20 + scp_shared(); }
C
  cat > "$nat_ws/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package scpnat

target shared.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "shared.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "shared.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2", "-DSCP_FLAG=1"] "cc"

target a.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "a.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "a.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

target b.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "b.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "b.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

target hook.count pkg : Unit := do
  Job.async do
    unless (← getNoBuild) do
      let log := pkg.dir / "hook.count.log"
      let prev ← if ← log.pathExists then IO.FS.readFile log else pure ""
      IO.FS.writeFile log (prev ++ "run\n")

lean_lib NatA where
  precompileModules := true
  extraDepTargets := #[`hook.count]
  moreLinkObjs := #[shared.o, a.o]

lean_lib NatB where
  precompileModules := true
  moreLinkObjs := #[shared.o, b.o]

@[default_target]
lean_lib App
LEAN
  cat > "$nat_ws/NatA/Core.lean" <<'LEAN'
namespace NatA
@[extern "scp_nat_a"]
opaque f (x : UInt32) : UInt32
end NatA
LEAN
  cat > "$nat_ws/NatB/Core.lean" <<'LEAN'
namespace NatB
@[extern "scp_nat_b"]
opaque g (x : UInt32) : UInt32
end NatB
LEAN
  cat > "$nat_ws/App/Both.lean" <<'LEAN'
import NatA.Core
import NatB.Core
#eval s!"BOTH={NatA.f 1},{NatB.g 2}"
LEAN
  cat > "$nat_ws/App/OnlyA1.lean" <<'LEAN'
import NatA.Core
#eval s!"A1={NatA.f 3}"
LEAN
  cat > "$nat_ws/App/OnlyA2.lean" <<'LEAN'
import NatA.Core
#eval s!"A2={NatA.f 4}"
LEAN
  cat > "$nat_ws/App/OnlyB.lean" <<'LEAN'
import NatB.Core
#eval s!"B={NatB.g 5}"
LEAN

  out_both=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/Both.lean)
  printf '%s\n' "$out_both" | grep -qF "BOTH=1012,1023"
  hook_runs=$(wc -l < "$nat_ws/hook.count.log")
  [ "$hook_runs" -eq 1 ] || { echo "expected hook.count to execute once on no-manifest cold build, got $hook_runs"; exit 1; }
  nc_count=$(find "$nat_ws/.lake/leap/natives-check" -mindepth 1 -maxdepth 1 -type d | wc -l)
  [ "$nc_count" -eq 1 ] || { echo "expected 1 context-keyed natives-check dir after priming Both, got $nc_count"; exit 1; }
  nc_rows=$(python3 -c 'import glob, json, sys; t = glob.glob(sys.argv[1] + "/*/table.json"); assert len(t) == 1; print(len(json.load(open(t[0]))["rows"]))' "$nat_ws/.lake/leap/natives-check")
  [ "$nc_rows" -eq 2 ] || { echo "expected 2 rows in natives-check table.json, got $nc_rows"; exit 1; }
  pre_count0=$(find "$scp_home/.cache/leap/native/precompiled" -name '*.so' | wc -l)
  [ "$pre_count0" -eq 2 ] || { echo "expected 2 precompiled .so files after priming Both, got $pre_count0"; exit 1; }

  # Subset sibling switches hit both WorkspaceCatalog and per-library natives-check (no new nc dirs, no rebuild).
  out_a1=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean)
  printf '%s\n' "$out_a1" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_a1" | grep -qF "A1=1014"
  ! printf '%s\n' "$out_a1" | grep -qF "Building native libraries..." || { echo "OnlyA1 rebuilt natives: $out_a1"; exit 1; }
  out_b=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_b" | grep -qF "B=1026"
  ! printf '%s\n' "$out_b" | grep -qF "Building native libraries..." || { echo "OnlyB rebuilt natives: $out_b"; exit 1; }
  nc_count2=$(find "$nat_ws/.lake/leap/natives-check" -mindepth 1 -maxdepth 1 -type d | wc -l)
  [ "$nc_count2" -eq 1 ] || { echo "subset switches unexpectedly created extra natives-check dirs: $nc_count2"; exit 1; }

  # `:facet` fallback skips inline native build when NatA is already verified.
  out_facet=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean:olean)
  printf '%s\n' "$out_facet" | grep -qF "A1=1014"
  ! printf '%s\n' "$out_facet" | grep -qF "Building native libraries..." || { echo ":facet fallback rebuilt fresh natives: $out_facet"; exit 1; }

  # Exclusive C edit #1 to a.c leaves unaffected OnlyB warm directly AND after switching through OnlyA.
  st_b0=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/b.o")
  st_sh0=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/shared.o")
  sed -i 's/x + 10/x + 100/' "$nat_ws/c/a.c"
  out_b_direct=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b_direct" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_b_direct" | grep -qF "B=1026"
  ! printf '%s\n' "$out_b_direct" | grep -qF "Building native libraries..." || { echo "exclusive edit to a.c invalidated OnlyB directly: $out_b_direct"; exit 1; }

  out_a1_new=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean)
  printf '%s\n' "$out_a1_new" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_a1_new" | grep -qF "A1=1104"
  st_b1=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/b.o")
  st_sh1=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/shared.o")
  [ "$st_b0" = "$st_b1" ] || { echo "editing a.c unexpectedly rebuilt b.o"; exit 1; }
  [ "$st_sh0" = "$st_sh1" ] || { echo "editing a.c unexpectedly rebuilt shared.o"; exit 1; }

  # Sibling OnlyA2 right after build_natives hits seeded natives-check; OnlyB stays warm after switching through OnlyA.
  out_a2=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA2.lean)
  printf '%s\n' "$out_a2" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_a2" | grep -qF "A2=1105"
  ! printf '%s\n' "$out_a2" | grep -qF "Building native libraries..." || { echo "OnlyA2 after build_natives rebuilt natives: $out_a2"; exit 1; }
  out_b_after_a=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b_after_a" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_b_after_a" | grep -qF "B=1026"
  ! printf '%s\n' "$out_b_after_a" | grep -qF "Building native libraries..." || { echo "OnlyB after OnlyA rebuilt natives: $out_b_after_a"; exit 1; }

  # Repeated exclusive edit #2 to a.c: rebuilds OnlyA1 and still leaves OnlyB warm.
  sed -i 's/x + 100/x + 200/' "$nat_ws/c/a.c"
  out_a1_r2=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean)
  printf '%s\n' "$out_a1_r2" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_a1_r2" | grep -qF "A1=1204"
  out_b_r2=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b_r2" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_b_r2" | grep -qF "B=1026"
  ! printf '%s\n' "$out_b_r2" | grep -qF "Building native libraries..." || { echo "repeated edit to a.c invalidated OnlyB: $out_b_r2"; exit 1; }

  # Real shared-input edit (c/shared.c) MUST invalidate BOTH NatB and NatA.
  sed -i 's/+ 1;/+ 5;/' "$nat_ws/c/shared.c"
  out_b_sh=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b_sh" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_b_sh" | grep -qF "B=1030"
  out_a1_sh=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean)
  printf '%s\n' "$out_a1_sh" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_a1_sh" | grep -qF "A1=1208"

  # Compiler-flag edit in lakefile.lean (-DSCP_FLAG=1 -> -DSCP_FLAG=2) MUST invalidate BOTH NatB and NatA.
  sed -i 's/-DSCP_FLAG=1/-DSCP_FLAG=2/' "$nat_ws/lakefile.lean"
  out_b_flag=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyB.lean)
  printf '%s\n' "$out_b_flag" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_b_flag" | grep -qF "B=2030"
  out_a1_flag=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/OnlyA1.lean)
  printf '%s\n' "$out_a1_flag" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_a1_flag" | grep -qF "A1=2208"

  # Deleting b.o while NatA stays fresh rebuilds ONLY NatB on App/Both.lean (leaving a.o untouched).
  st_a0=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/a.o")
  rm -f "$nat_ws/.lake/build/c/b.o"
  out_both2=$(run_scp_in "$nat_ws" "$LEAP" build --no-olean App/Both.lean)
  printf '%s\n' "$out_both2" | grep -qF "BOTH=2206,2027"
  st_a1=$(stat -c '%Y:%i' "$nat_ws/.lake/build/c/a.o")
  [ "$st_a0" = "$st_a1" ] || { echo "rebuilding missing b.o unexpectedly rebuilt a.o"; exit 1; }

  pre_count1=$(find "$scp_home/.cache/leap/native/precompiled" -name '*.so' | wc -l)
  [ "$pre_count1" -eq 2 ] || { echo "precompiled .so count duplicated ($pre_count0 -> $pre_count1)"; exit 1; }
  check_state_clean "$nat_ws/.lake/leap"

  # Step 8: 9-library workspace (> plan_cache KEEP=8) must retain all 9 rows without self-eviction,
  # hit warm with zero native rebuilds, and still invalidate when any C input changes.
  nat9_ws="$scp_dir/nat9-ws"
  mkdir -p "$nat9_ws/c" "$nat9_ws/App"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$nat9_ws/lean-toolchain"
  {
    printf 'import Lake\nopen Lake DSL\npackage scp_nat9\n'
    for i in 1 2 3 4 5 6 7 8 9; do
      mkdir -p "$nat9_ws/Nat$i"
      printf '#include <stdint.h>\nuint32_t scp9_%d(uint32_t x) { return x + %d; }\n' "$i" "$i" > "$nat9_ws/c/lib$i.c"
      printf 'target lib%d.o pkg : System.FilePath := do\n  let oFile := pkg.buildDir / "c" / "lib%d.o"\n  let srcJob ← inputTextFile <| pkg.dir / "c" / "lib%d.c"\n  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"\n' "$i" "$i" "$i"
      printf 'lean_lib Nat%d where\n  precompileModules := true\n  moreLinkObjs := #[lib%d.o]\n' "$i" "$i"
      printf 'namespace Nat%d\n@[extern "scp9_%d"]\nopaque f (x : UInt32) : UInt32\nend Nat%d\n' "$i" "$i" "$i" > "$nat9_ws/Nat$i/Core.lean"
    done
    printf '@[default_target]\nlean_lib App\n'
  } > "$nat9_ws/lakefile.lean"
  {
    for i in 1 2 3 4 5 6 7 8 9; do printf 'import Nat%d.Core\n' "$i"; done
    printf '#eval s!"SUM9={Nat1.f 0 + Nat2.f 0 + Nat3.f 0 + Nat4.f 0 + Nat5.f 0 + Nat6.f 0 + Nat7.f 0 + Nat8.f 0 + Nat9.f 0}"\n'
  } > "$nat9_ws/App/All9.lean"
  printf 'import Nat1.Core\n#eval s!"ONE9={Nat1.f 0}"\n' > "$nat9_ws/App/Only1.lean"

  out9_cold=$(run_scp_in "$nat9_ws" "$LEAP" build --no-olean App/All9.lean)
  printf '%s\n' "$out9_cold" | grep -qF "SUM9=45"
  nc9_rows=$(python3 -c 'import glob, json, sys; t = glob.glob(sys.argv[1] + "/*/table.json"); assert len(t) == 1; print(len(json.load(open(t[0]))["rows"]))' "$nat9_ws/.lake/leap/natives-check")
  [ "$nc9_rows" -eq 9 ] || { echo "expected 9 rows in 9-lib natives-check table.json, got $nc9_rows"; exit 1; }
  out9_warm=$(run_scp_in "$nat9_ws" "$LEAP" build --no-olean App/All9.lean)
  printf '%s\n' "$out9_warm" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out9_warm" | grep -qF "SUM9=45"
  ! printf '%s\n' "$out9_warm" | grep -qF "Building native libraries..." || { echo "9-lib warm hit self-evicted: $out9_warm"; exit 1; }
  out9_one=$(run_scp_in "$nat9_ws" "$LEAP" build --no-olean App/Only1.lean)
  printf '%s\n' "$out9_one" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out9_one" | grep -qF "ONE9=1"
  ! printf '%s\n' "$out9_one" | grep -qF "Building native libraries..." || { echo "9-lib Only1 rebuilt natives: $out9_one"; exit 1; }
  sed -i 's/x + 1/x + 101/' "$nat9_ws/c/lib1.c"
  out9_edit=$(run_scp_in "$nat9_ws" "$LEAP" build --no-olean App/All9.lean)
  printf '%s\n' "$out9_edit" | grep -qF "Building native libraries..."
  printf '%s\n' "$out9_edit" | grep -qF "SUM9=145"
  check_state_clean "$nat9_ws/.lake/leap"

  # Step 9: Workspace with a pre-existing `lake-manifest.json` (like real git-checked-out repos):
  # cold `leap build` completes in a single `LakeOptions meta` pass with inline natives + inline
  # `natives-check` seeding, and the immediate next cached-plan edit and subset switch must hit the
  # unified `natives-check` table without spawning `Building native libraries...`. Changing `CC` or
  # editing a C source must still invalidate cleanly.
  nat_in_ws="$scp_dir/nat-inline-ws"
  mkdir -p "$nat_in_ws/c" "$nat_in_ws/NatA" "$nat_in_ws/NatB" "$nat_in_ws/App"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$nat_in_ws/lean-toolchain"
  cat > "$nat_in_ws/lake-manifest.json" <<'JSON'
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "scpinline",
 "lakeDir": ".lake",
 "fixedToolchain": false}
JSON
  cat > "$nat_in_ws/c/a.c" <<'C'
#include <stdint.h>
uint32_t scp_in_a(uint32_t x) { return x + 10; }
C
  cat > "$nat_in_ws/c/b.c" <<'C'
#include <stdint.h>
uint32_t scp_in_b(uint32_t x) { return x + 20; }
C
  cat > "$nat_in_ws/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package scpinline

target env.stamp pkg : System.FilePath := do
  let stamp := pkg.buildDir / "env.stamp"
  let cc := (← getLeanCc).toString
  Job.async do
    addPureTrace cc "cc"
    buildFileUnlessUpToDate' stamp do
      let probe ← Lake.captureProc {
        cmd := "sh"
        args := #["-c", "printf '%s|%s|%s' \"$(command -v lean)\" \"${LAKE_NO_CACHE:-}\" \"${LEAN_CC:-}\""]
      }
      IO.FS.createDirAll pkg.buildDir
      IO.FS.writeFile stamp probe
    return stamp

target a.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "a.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "a.c"
  let cc := (← getLeanCc).toString
  buildO oFile srcJob #[] #["-fPIC", "-O2"] cc (extraDepTrace := pure (BuildTrace.ofHash (pureHash cc) cc))

target b.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "b.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "b.c"
  let cc := (← getLeanCc).toString
  buildO oFile srcJob #[] #["-fPIC", "-O2"] cc (extraDepTrace := pure (BuildTrace.ofHash (pureHash cc) cc))

lean_lib NatA where
  precompileModules := true
  extraDepTargets := #[`env.stamp]
  moreLinkObjs := #[a.o]

lean_lib NatB where
  precompileModules := true
  moreLinkObjs := #[b.o]

@[default_target]
lean_lib App
LEAN
  cat > "$nat_in_ws/NatA/Core.lean" <<'LEAN'
namespace NatA
@[extern "scp_in_a"]
opaque f (x : UInt32) : UInt32
end NatA
LEAN
  cat > "$nat_in_ws/NatB/Core.lean" <<'LEAN'
namespace NatB
@[extern "scp_in_b"]
opaque g (x : UInt32) : UInt32
end NatB
LEAN
  cat > "$nat_in_ws/App/Both.lean" <<'LEAN'
import NatA.Core
import NatB.Core
#eval s!"IN_BOTH={NatA.f 1},{NatB.g 2}"
LEAN
  cat > "$nat_in_ws/App/OnlyA.lean" <<'LEAN'
import NatA.Core
#eval s!"IN_A={NatA.f 3}"
LEAN

  manifest_before=$(stat -c '%Y:%i' "$nat_in_ws/lake-manifest.json")
  out_in_cold=$(unset LEAN_CC; run_scp_in "$nat_in_ws" "$LEAP" build --no-olean App/Both.lean)
  printf '%s\n' "$out_in_cold" | grep -qF "IN_BOTH=11,22"
  manifest_after=$(stat -c '%Y:%i' "$nat_in_ws/lake-manifest.json")
  [ "$manifest_before" = "$manifest_after" ] || { echo "pre-existing lake-manifest.json was rewritten on cold build"; exit 1; }
  cold_nat_banners=$(printf '%s\n' "$out_in_cold" | grep -cF "Building native libraries..." || true)
  [ "$cold_nat_banners" -eq 1 ] || { echo "expected single inline native build banner on cold build, got $cold_nat_banners: $out_in_cold"; exit 1; }
  expected_child_env="$nat_in_ws/.lake/leap/bin/lean|1|"
  got_inline_env=$(cat "$nat_in_ws/.lake/build/env.stamp")
  [ "$got_inline_env" = "$expected_child_env" ] || { echo "inline native rawProc env mismatch: expected '$expected_child_env', got '$got_inline_env'"; exit 1; }
  in_nc_count=$(find "$nat_in_ws/.lake/leap/natives-check" -mindepth 1 -maxdepth 1 -type d | wc -l)
  [ "$in_nc_count" -eq 1 ] || { echo "expected 1 unified natives-check dir after inline cold build, got $in_nc_count"; exit 1; }
  in_nc_rows=$(python3 -c 'import glob, json, sys; t = glob.glob(sys.argv[1] + "/*/table.json"); assert len(t) == 1; print(len(json.load(open(t[0]))["rows"]))' "$nat_in_ws/.lake/leap/natives-check")
  [ "$in_nc_rows" -eq 2 ] || { echo "expected 2 inline natives-check rows, got $in_nc_rows"; exit 1; }

  # First cached-plan edit immediately after cold build must hit unified natives-check with zero rebuilds.
  printf '\n-- first edit after cold inline build\n' >> "$nat_in_ws/App/Both.lean"
  out_in_edit=$(unset LEAN_CC; run_scp_in "$nat_in_ws" "$LEAP" build --no-olean App/Both.lean)
  printf '%s\n' "$out_in_edit" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_in_edit" | grep -qF "IN_BOTH=11,22"
  ! printf '%s\n' "$out_in_edit" | grep -qF "Building native libraries..." || { echo "first edit after inline cold build missed natives-check: $out_in_edit"; exit 1; }

  # Immediate subset sibling switch also hits unified natives-check with 1 table dir.
  out_in_sub=$(unset LEAN_CC; run_scp_in "$nat_in_ws" "$LEAP" build --no-olean App/OnlyA.lean)
  printf '%s\n' "$out_in_sub" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_in_sub" | grep -qF "IN_A=13"
  ! printf '%s\n' "$out_in_sub" | grep -qF "Building native libraries..." || { echo "subset switch after inline cold build missed natives-check: $out_in_sub"; exit 1; }
  in_nc_count2=$(find "$nat_in_ws/.lake/leap/natives-check" -mindepth 1 -maxdepth 1 -type d | wc -l)
  [ "$in_nc_count2" -eq 1 ] || { echo "expected still 1 unified natives-check dir, got $in_nc_count2"; exit 1; }

  # Deterministic standalone `LakeOptions natives` path (cached workspace plan + missing native output):
  # must preserve prepared PATH + LAKE_NO_CACHE=1 in rawProc when recreating `env.stamp`.
  rm -f "$nat_in_ws/.lake/build/env.stamp"
  out_in_standalone=$(unset LEAN_CC; run_scp_in "$nat_in_ws" "$LEAP" build --no-olean App/OnlyA.lean)
  printf '%s\n' "$out_in_standalone" | grep -qF "Using cached workspace plan."
  printf '%s\n' "$out_in_standalone" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_in_standalone" | grep -qF "IN_A=13"
  got_standalone_env=$(cat "$nat_in_ws/.lake/build/env.stamp")
  [ "$got_standalone_env" = "$expected_child_env" ] || { echo "standalone native rawProc env mismatch: expected '$expected_child_env', got '$got_standalone_env'"; exit 1; }

  # Changing LEAN_CC invalidates the per-library natives-check row cleanly (withNativesSysroot observes LEAN_CC),
  # reruns native compilation with `my-cc.sh`, and updates `env.stamp` with the new compiler.
  cat > "$nat_in_ws/my-cc.sh" <<SH
#!/bin/sh
touch "$nat_in_ws/cc.ran"
exec cc "\$@"
SH
  chmod +x "$nat_in_ws/my-cc.sh"
  out_in_cc=$(LEAN_CC="$nat_in_ws/my-cc.sh" run_scp_in "$nat_in_ws" "$LEAP" build --no-olean App/OnlyA.lean)
  printf '%s\n' "$out_in_cc" | grep -qF "Building native libraries..."
  printf '%s\n' "$out_in_cc" | grep -qF "IN_A=13"
  [ -f "$nat_in_ws/cc.ran" ] || { echo "changing LEAN_CC did not rerun native compiler"; exit 1; }
  expected_cc_env="$nat_in_ws/.lake/leap/bin/lean|1|$nat_in_ws/my-cc.sh"
  got_cc_env=$(cat "$nat_in_ws/.lake/build/env.stamp")
  [ "$got_cc_env" = "$expected_cc_env" ] || { echo "LEAN_CC native rawProc env mismatch: expected '$expected_cc_env', got '$got_cc_env'"; exit 1; }
  check_state_clean "$nat_in_ws/.lake/leap"

  echo "ok (sibling catalog hit, lexical symlink + external ws_link, primed-vs-reconfigure parity on .. / . / // / stray symlink / facets, per-library natives-check + 9-lib retention + inline build_natives seeding + pre-manifest inline natives-check hit + partial native rebuild)"
) 2>&1
scp_rc=$?
row sibling-catalog-parity $(( scp_rc == 0 )) "$scp_detail"
rm -rf "$scp_dir" "$scp_home"

# staged-query-shim-replay: staged-query fixture (caughtLow 100 immediate, pendingLow 100 deferred,
# restoredHigh 20000 deferred, explicitZero 0 deferred) in a 20k-heartbeat workspace with a
# warning-producing dependency across `leap lean`, `leap env lean`, `lake env lean`, and raw `lean`
# shim (cold/warm diagnostic behavior, dep warning replay vs raw isolation, explicit `-DwarningAsError=true`
# promotion, and `--wfail` vs target-only WAE).
sqs_dir="$w/staged-query-shim-replay"
sqs_home="$w/home-staged-query-shim-replay"
rm -rf "$sqs_dir" "$sqs_home"
mkdir -p "$sqs_dir/ws/App" "$sqs_dir/ws/.lake/packages/warndep/WarnDep" "$sqs_dir/bin" "$sqs_home/.cache/leap/toolchains"
ln -sfn "$set" "$sqs_home/.cache/leap/toolchains/$LEAN_ELAN"
for shared_cache in native prepared image-hashes; do
  [ -e "$HOME/.cache/leap/$shared_cache" ] && ln -sfn "$HOME/.cache/leap/$shared_cache" "$sqs_home/.cache/leap/$shared_cache"
done
ln -sfn "$BIN" "$sqs_dir/bin/leap"
ln -sfn "$BIN" "$sqs_dir/bin/lake"
ln -sfn "$BIN" "$sqs_dir/bin/lean"

sqs_detail=$(
  set -euo pipefail
  LEAP="$sqs_dir/bin/leap"
  LAKE="$sqs_dir/bin/lake"
  LEAN="$sqs_dir/bin/lean"
  ws="$sqs_dir/ws"
  run_sqs() {
    (cd "$ws" && HOME="$sqs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$@") 2>&1
  }
  expect_ok_count_eq() {
    local want=$1 needle=$2; shift 2
    local txt mcnt
    txt=$(run_sqs "$@") || { echo "unexpected fail ($*): ${txt: -400}"; exit 1; }
    mcnt=$(printf '%s\n' "$txt" | grep -cF -- "$needle" || true)
    [ "$mcnt" -eq "$want" ] || { echo "expected $want matches of '$needle' (got $mcnt) in ($*): ${txt: -400}"; exit 1; }
  }
  expect_ok_lacks() {
    local needle=$1; shift
    local txt
    txt=$(run_sqs "$@") || { echo "unexpected fail ($*): ${txt: -400}"; exit 1; }
    if printf '%s\n' "$txt" | grep -qF -- "$needle"; then
      echo "unexpected '$needle' in ($*): ${txt: -400}"; exit 1
    fi
  }
  expect_fail_has_lacks() {
    local want_has=$1 want_lacks=$2; shift 2
    local txt rc=0
    txt=$(run_sqs "$@") || rc=$?
    [ "$rc" -ne 0 ] || { echo "expected fail ($*) got 0: ${txt: -400}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$want_has" || { echo "missing '$want_has' in fail ($*): ${txt: -400}"; exit 1; }
    if [ -n "$want_lacks" ] && printf '%s\n' "$txt" | grep -qF -- "$want_lacks"; then
      echo "unexpected '$want_lacks' in fail ($*): ${txt: -400}"; exit 1
    fi
  }
  expect_ok_has_lacks() {
    local want_has=$1 want_lacks=$2; shift 2
    local txt
    txt=$(run_sqs "$@") || { echo "unexpected fail ($*): ${txt: -400}"; exit 1; }
    printf '%s\n' "$txt" | grep -qF -- "$want_has" || { echo "missing '$want_has' in ($*): ${txt: -400}"; exit 1; }
    if [ -n "$want_lacks" ] && printf '%s\n' "$txt" | grep -qF -- "$want_lacks"; then
      echo "unexpected '$want_lacks' in ($*): ${txt: -400}"; exit 1
    fi
  }

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/.lake/packages/warndep/lean-toolchain"
  cat > "$ws/.lake/packages/warndep/lakefile.toml" <<'TOML'
name = "warndep"
defaultTargets = ["WarnDep"]
[[lean_lib]]
name = "WarnDep"
TOML
  cat > "$ws/.lake/packages/warndep/WarnDep/Warn.lean" <<'LEAN'
def warnDepFn (unusedDepVar : Nat) : Nat := 0
LEAN
  cat > "$ws/.lake/packages/warndep/WarnDep.lean" <<'LEAN'
import WarnDep.Warn
LEAN
  cat > "$ws/lakefile.toml" <<'TOML'
name = "sqsapp"
defaultTargets = ["App"]
[leanOptions]
maxHeartbeats = 20000
[[require]]
name = "warndep"
path = ".lake/packages/warndep"
[[lean_lib]]
name = "App"
TOML

  cat > "$ws/App/StagedQuery.lean" <<'LEAN'
import WarnDep.Warn
import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.AddDecl

open Lean Meta Elab Tactic

def sqUseDep : Nat := warnDepFn 0

def queryCountdown : Nat → Nat
  | 0 => 0
  | n+1 => queryCountdown n

elab "stageQuery " n:num mode:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `auxiliary
  let ty ← mkEq (mkApp (mkConst ``queryCountdown) (mkNatLit 30000)) (mkNatLit 0)
  let proof ← mkEqRefl (mkNatLit 0)
  let deferred := mode.getId == `deferred
  let action : CoreM Bool := do
    try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o n.getNat) deferred) do
        addDecl (.thmDecl { name, levelParams := [], type := ty, value := proof })
      return true
    catch _ => return false
  let returned ← liftM action
  let expected := n.getNat != 100
  unless returned == (deferred || expected) do throwError "unexpected addDecl result"
  let _ ← getConstInfo name
  let env ← getEnv
  unless (Kernel.check env {} (mkConst name)).isOk == expected do
    throwError "first kernel query disagrees for {name}"
  unless (env.toKernelEnv.find? name).isSome == expected do
    throwError "checked environment disagrees for {name}"
  (← getMainGoal).assign (mkConst ``True.intro)
  replaceMainGoal []

theorem caughtLow : True := by stageQuery 100 immediate
theorem restoredHigh : True := by stageQuery 20000 deferred
theorem explicitZero : True := by stageQuery 0 deferred

run_meta do
  let env ← getEnv
  for (name, expected) in [(`caughtLow.auxiliary, false), (`restoredHigh.auxiliary, true), (`explicitZero.auxiliary, true)] do
    unless (env.toKernelEnv.find? name).isSome == expected && (Kernel.check env {} (mkConst name)).isOk == expected do
      throwError "wrong published declaration {name}"
LEAN

  cat > "$ws/App/StagedQueryPendingLow.lean" <<'LEAN'
import WarnDep.Warn
import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.AddDecl

open Lean Meta Elab Tactic

def sqPendingUseDep : Nat := warnDepFn 0

def queryCountdownP : Nat → Nat
  | 0 => 0
  | n+1 => queryCountdownP n

elab "stageQueryP " n:num mode:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `auxiliary
  let ty ← mkEq (mkApp (mkConst ``queryCountdownP) (mkNatLit 30000)) (mkNatLit 0)
  let proof ← mkEqRefl (mkNatLit 0)
  let deferred := mode.getId == `deferred
  let action : CoreM Bool := do
    try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o n.getNat) deferred) do
        addDecl (.thmDecl { name, levelParams := [], type := ty, value := proof })
      return true
    catch _ => return false
  let returned ← liftM action
  let expected := n.getNat != 100
  unless returned == (deferred || expected) do throwError "unexpected addDecl result"
  let _ ← getConstInfo name
  let env ← getEnv
  unless (Kernel.check env {} (mkConst name)).isOk == expected do
    throwError "first kernel query disagrees for {name}"
  unless (env.toKernelEnv.find? name).isSome == expected do
    throwError "checked environment disagrees for {name}"
  (← getMainGoal).assign (mkConst ``True.intro)
  replaceMainGoal []

theorem caughtLowP : True := by stageQueryP 100 immediate
theorem pendingLowP : True := by stageQueryP 100 deferred
theorem restoredHighP : True := by stageQueryP 20000 deferred
theorem explicitZeroP : True := by stageQueryP 0 deferred

run_meta do
  let env ← getEnv
  for (name, expected) in [
    (`caughtLowP.auxiliary, false),
    (`pendingLowP.auxiliary, false),
    (`restoredHighP.auxiliary, true),
    (`explicitZeroP.auxiliary, true)
  ] do
    unless (env.toKernelEnv.find? name).isSome == expected && (Kernel.check env {} (mkConst name)).isOk == expected do
      throwError "wrong published declaration {name}"
LEAN

  cat > "$ws/App/StagedQueryWarn.lean" <<'LEAN'
import App.StagedQuery

def targetOwnWarn (unusedTargetVar : Nat) : Nat := sqUseDep
LEAN

  cat > "$ws/App.lean" <<'LEAN'
import App.StagedQuery
LEAN

  # 1. Prebuild stock `.olean`s and warm `leap build App` (20k workspace + warning dep).
  (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" build App) >/dev/null 2>&1
  expect_ok_count_eq 1 'Variable name `unusedDepVar`' "$LEAP" build App
  expect_ok_count_eq 1 'Variable name `unusedDepVar`' "$LEAP" build App

  # 2. Clean staged-query target (`caughtLow`, `restoredHigh`, `explicitZero`) across all entrypoints (cold & warm).
  expect_ok_count_eq 1 'Variable name `unusedDepVar`' "$LEAP" lean App/StagedQuery.lean
  expect_ok_count_eq 1 'Variable name `unusedDepVar`' "$LEAP" lean App/StagedQuery.lean
  # Target-only -DwarningAsError=true on `leap lean` does not promote upstream dep warning; `--wfail` does.
  expect_ok_count_eq 1 'Variable name `unusedDepVar`' "$LEAP" lean -DwarningAsError=true App/StagedQuery.lean
  expect_fail_has_lacks 'Variable name `unusedDepVar`' "" "$LEAP" lean --wfail App/StagedQuery.lean
  # Raw shim entrypoints (`leap env lean`, `lake env lean`, raw `lean` shim) never replay upstream dep warnings (cold & warm).
  expect_ok_lacks "unusedDepVar" "$LEAP" env lean -DmaxHeartbeats=20000 App/StagedQuery.lean
  expect_ok_lacks "unusedDepVar" "$LEAP" env lean -DmaxHeartbeats=20000 App/StagedQuery.lean
  expect_ok_lacks "unusedDepVar" "$LAKE" env lean -DmaxHeartbeats=20000 App/StagedQuery.lean
  expect_ok_lacks "unusedDepVar" "$LAKE" env lean -DmaxHeartbeats=20000 App/StagedQuery.lean
  expect_ok_lacks "unusedDepVar" "$LEAN" -DmaxHeartbeats=20000 App/StagedQuery.lean
  expect_ok_lacks "unusedDepVar" "$LEAN" -DmaxHeartbeats=20000 App/StagedQuery.lean

  # 3. Deferred low-budget publication (`pendingLowP` 100 deferred): `addDecl` returns true, declaration stays unpublished,
  #    and deferred kernel timeout fails consistently across stock, `leap lean`, `leap env lean`, `lake env lean`, and raw `lean` shim (cold & warm).
  stock_pend_rc=0
  stock_pend_out=$(cd "$ws" && PATH="$TC:$PATH" "$TC/lake" env "$TC/lean" -DmaxHeartbeats=20000 App/StagedQueryPendingLow.lean 2>&1) || stock_pend_rc=$?
  [ "$stock_pend_rc" -ne 0 ] || { echo "stock StagedQueryPendingLow unexpectedly succeeded"; exit 1; }
  printf '%s\n' "$stock_pend_out" | grep -qF "(kernel) deterministic timeout" || { echo "stock missing kernel timeout: $stock_pend_out"; exit 1; }
  ! printf '%s\n' "$stock_pend_out" | grep -qF "wrong published declaration" || { echo "stock publication check failed: $stock_pend_out"; exit 1; }

  for run_idx in 1 2; do
    txt_lp=""
    rc_lp=0
    txt_lp=$(run_sqs "$LEAP" lean App/StagedQueryPendingLow.lean) || rc_lp=$?
    [ "$rc_lp" -ne 0 ] || { echo "leap lean StagedQueryPendingLow run $run_idx unexpectedly passed"; exit 1; }
    printf '%s\n' "$txt_lp" | grep -qF "(kernel) deterministic timeout" || { echo "leap lean missing kernel timeout (run $run_idx): ${txt_lp: -400}"; exit 1; }
    ! printf '%s\n' "$txt_lp" | grep -qF "wrong published declaration" || { echo "leap lean publication mismatch (run $run_idx): ${txt_lp: -400}"; exit 1; }
    dep_cnt=$(printf '%s\n' "$txt_lp" | grep -cF 'Variable name `unusedDepVar`' || true)
    [ "$dep_cnt" -eq 1 ] || { echo "leap lean StagedQueryPendingLow expected 1 unusedDepVar (got $dep_cnt, run $run_idx): ${txt_lp: -400}"; exit 1; }

    expect_fail_has_lacks "(kernel) deterministic timeout" "unusedDepVar" "$LEAP" env lean -DmaxHeartbeats=20000 App/StagedQueryPendingLow.lean
    expect_fail_has_lacks "(kernel) deterministic timeout" "wrong published declaration" "$LEAP" env lean -DmaxHeartbeats=20000 App/StagedQueryPendingLow.lean
    expect_fail_has_lacks "(kernel) deterministic timeout" "unusedDepVar" "$LAKE" env lean -DmaxHeartbeats=20000 App/StagedQueryPendingLow.lean
    expect_fail_has_lacks "(kernel) deterministic timeout" "unusedDepVar" "$LEAN" -DmaxHeartbeats=20000 App/StagedQueryPendingLow.lean
  done

  # 4. Target-own warning cold/warm diagnostic behavior & explicit `-DwarningAsError=true` promotion across all entrypoints.
  for run_idx in 1 2; do
    expect_ok_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LEAP" env lean -DmaxHeartbeats=20000 App/StagedQueryWarn.lean
    expect_ok_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LAKE" env lean -DmaxHeartbeats=20000 App/StagedQueryWarn.lean
    expect_ok_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LEAN" -DmaxHeartbeats=20000 App/StagedQueryWarn.lean

    expect_fail_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LEAP" env lean -DmaxHeartbeats=20000 -DwarningAsError=true App/StagedQueryWarn.lean
    expect_fail_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LAKE" env lean -DmaxHeartbeats=20000 -DwarningAsError=true App/StagedQueryWarn.lean
    expect_fail_has_lacks 'Variable name `unusedTargetVar`' "unusedDepVar" "$LEAN" -DmaxHeartbeats=20000 -DwarningAsError=true App/StagedQueryWarn.lean

    txt_lw=$(run_sqs "$LEAP" lean App/StagedQueryWarn.lean) || { echo "leap lean StagedQueryWarn failed (run $run_idx): ${txt_lw: -400}"; exit 1; }
    [ "$(printf '%s\n' "$txt_lw" | grep -cF 'Variable name `unusedDepVar`' || true)" -eq 1 ] || { echo "leap lean StagedQueryWarn dep warn count != 1 (run $run_idx): ${txt_lw: -400}"; exit 1; }
    [ "$(printf '%s\n' "$txt_lw" | grep -cF 'Variable name `unusedTargetVar`' || true)" -eq 1 ] || { echo "leap lean StagedQueryWarn target warn count != 1 (run $run_idx): ${txt_lw: -400}"; exit 1; }
    expect_fail_has_lacks 'Variable name `unusedTargetVar`' "" "$LEAP" lean -DwarningAsError=true App/StagedQueryWarn.lean
  done

  echo "ok (20k workspace + warning dep: staged-query caughtLow/pendingLow/restoredHigh/explicitZero, cold/warm leap lean + leap env lean + lake env lean + raw lean shim, explicit -DwarningAsError=true and --wfail)"
) 2>&1
sqs_rc=$?
row staged-query-shim-replay $(( sqs_rc == 0 )) "$sqs_detail"
rm -rf "$sqs_dir" "$sqs_home"

# raw-lean-output-diff: byte-identical stdout, stderr (empty on normal runs), and exit code
# between stock `lake env lean` and Leap's `leap env lean`, `lake env lean`, and raw `lean` shim
# across infos (`#eval`, `logInfo` with tabs/whitespace/multiline), warnings, errors, named errors,
# `-DprintMessageEndPos=true`, `-DwarningAsError=true`, path spellings, scratch files, malformed
# import headers, cold/warm cache, and warning-producing dependencies.
rlo_dir="$w/raw-lean-output-diff"
rlo_home="$w/home-raw-lean-output-diff"
rm -rf "$rlo_dir" "$rlo_home"
mkdir -p "$rlo_dir/bin" "$rlo_dir/ws/App" "$rlo_home/.cache/leap/toolchains"
ln -sfn "$set" "$rlo_home/.cache/leap/toolchains/$LEAN_ELAN"
for shared_cache in native prepared image-hashes; do
  [ -e "$HOME/.cache/leap/$shared_cache" ] && ln -sfn "$HOME/.cache/leap/$shared_cache" "$rlo_home/.cache/leap/$shared_cache"
done
ln -sfn "$BIN" "$rlo_dir/bin/leap"
ln -sfn "$BIN" "$rlo_dir/bin/lake"
ln -sfn "$BIN" "$rlo_dir/bin/lean"

rlo_detail=$(
  set -euo pipefail
  LEAP="$rlo_dir/bin/leap"
  LAKE="$rlo_dir/bin/lake"
  LEAN="$rlo_dir/bin/lean"
  ws="$rlo_dir/ws"
  outd="$rlo_dir/cmp"
  mkdir -p "$outd"

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
  cat > "$ws/lakefile.toml" <<'TOML'
name = "rlo"
defaultTargets = ["App"]
[[lean_lib]]
name = "App"
TOML

  cat > "$ws/App/WarnDep.lean" <<'LEAN'
def depWarnFn (unusedDep : Nat) : Nat := 7
LEAN
  cat > "$ws/App/Info.lean" <<'LEAN'
import Lean
import App.WarnDep
open Lean
#eval IO.println "EXPORT\tfoo\tbar"
#eval IO.println "  leading_and_trailing  "
#eval IO.println "line1\nline2"
run_meta do
  logInfo m!"INFO_ONLY:{depWarnFn 0}"
#check @Nat.succ
LEAN
  cat > "$ws/App/Warn.lean" <<'LEAN'
import App.WarnDep
def warnOne (unusedA : Nat) : Nat := depWarnFn 0
theorem warnTwo : True := by sorry
#eval IO.println "AFTER_WARN"
LEAN
  cat > "$ws/App/Err.lean" <<'LEAN'
import App.WarnDep
#eval IO.println "BEFORE_ERR"
def warnBeforeErr (unusedB : Nat) : Nat := depWarnFn 0
def badIdent : Nat := noSuchRawLeanIdent
def badType : Nat := "not_a_nat"
LEAN
  cat > "$ws/App/BadHeader.lean" <<'LEAN'
import
LEAN
  cat > "$ws/Scratch.lean" <<'LEAN'
import App.WarnDep
#eval IO.println "SCRATCH\tROW"
def scratchWarn (unusedS : Nat) : Nat := depWarnFn 0
LEAN
  cat > "$ws/App.lean" <<'LEAN'
import App.WarnDep
LEAN

  # Build stock App.WarnDep so stock `lake env lean` resolves imports cleanly.
  (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" build App.WarnDep) >/dev/null 2>&1

  # Compare stock `lake env lean <args...>` against a Leap raw entrypoint byte-for-byte.
  cmp_raw() {
    local label=$1 entry=$2; shift 2
    local s_out="$outd/${label}.stock.out" s_err="$outd/${label}.stock.err"
    local l_out="$outd/${label}.leap.out"  l_err="$outd/${label}.leap.err"
    local s_rc=0 l_rc=0
    (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" env "$TC/lean" "$@") >"$s_out" 2>"$s_err" || s_rc=$?
    case "$entry" in
      leap_env) (cd "$ws" && HOME="$rlo_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$LEAP" env lean "$@") >"$l_out" 2>"$l_err" || l_rc=$? ;;
      lake_env) (cd "$ws" && HOME="$rlo_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$LAKE" env lean "$@") >"$l_out" 2>"$l_err" || l_rc=$? ;;
      raw_lean) (cd "$ws" && HOME="$rlo_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$LEAN" "$@") >"$l_out" 2>"$l_err" || l_rc=$? ;;
      *) echo "unknown entry $entry"; exit 1 ;;
    esac
    if [ "$s_rc" -ne "$l_rc" ]; then
      echo "$label: exit mismatch stock=$s_rc leap=$l_rc"
      echo "--- stock stdout ---"; cat "$s_out"; echo "--- leap stdout ---"; cat "$l_out"
      echo "--- stock stderr ---"; cat "$s_err"; echo "--- leap stderr ---"; cat "$l_err"
      exit 1
    fi
    if ! cmp -s "$s_out" "$l_out"; then
      echo "$label: stdout mismatch"
      diff -u "$s_out" "$l_out" || true
      exit 1
    fi
    if ! cmp -s "$s_err" "$l_err"; then
      echo "$label: stderr mismatch"
      diff -u "$s_err" "$l_err" || true
      exit 1
    fi
    if [ -s "$l_err" ]; then
      echo "$label: expected empty stderr, got: $(cat "$l_err")"
      exit 1
    fi
  }

  # Cold and warm info (`#eval` tabs/whitespace/multiline, `logInfo`, `#check`) with warning-producing dep.
  cmp_raw info-cold-leap      leap_env App/Info.lean
  cmp_raw info-warm-leap      leap_env App/Info.lean
  cmp_raw info-warm-lake      lake_env App/Info.lean
  cmp_raw info-warm-lean      raw_lean App/Info.lean

  # Warnings (`unusedVariables`, `sorry`) + `#eval` in order, plus `-DwarningAsError=true` and `-DprintMessageEndPos=true`.
  cmp_raw warn-cold-leap      leap_env App/Warn.lean
  cmp_raw warn-warm-lake      lake_env App/Warn.lean
  cmp_raw warn-warm-lean      raw_lean App/Warn.lean
  cmp_raw warn-wae-leap       leap_env -DwarningAsError=true App/Warn.lean
  cmp_raw warn-endpos-leap    leap_env -DprintMessageEndPos=true App/Warn.lean
  cmp_raw warn-weakend-lake   lake_env -Dweak.printMessageEndPos=true App/Warn.lean

  # Mixed info + warning + named error + unnamed error, across path spellings (`App/...`, `./App/...`, absolute).
  cmp_raw err-rel-leap        leap_env App/Err.lean
  cmp_raw err-dot-lake        lake_env ./App/Err.lean
  cmp_raw err-abs-lean        raw_lean "$ws/App/Err.lean"
  cmp_raw err-endpos-leap     leap_env -DprintMessageEndPos=true App/Err.lean

  # Malformed import header and standalone scratch file outside declared libraries.
  cmp_raw bad-header-leap     leap_env App/BadHeader.lean
  cmp_raw bad-header-lake     lake_env App/BadHeader.lean
  cmp_raw scratch-leap        leap_env Scratch.lean
  cmp_raw scratch-lean        raw_lean ./Scratch.lean

  echo "ok (18 byte-identical stdout/stderr/exit differential checks across leap env lean, lake env lean, raw lean shim)"
) 2>&1
rlo_rc=$?
row raw-lean-output-diff $(( rlo_rc == 0 )) "$rlo_detail"
rm -rf "$rlo_dir" "$rlo_home"

# Differential parity of generated auxiliary declaration names (`auxDeclNGen` semantics): every non-`_eval` constant
# name emitted by Leap matches stock Lean 4.36 across `where finally` + `abstractProof` (public `assemble₁._proof_3`),
# private `auxLemmasExt` reuse across `def`s, `structure` projections/`_default`/`_flat_ctor`, `local elab`,
# imported matcher splitter `_sparseCasesOn` + `else_eq`, and cross-branch `realizeConst` in async theorems.
adn_dir=$w/aux-decl-ngen
adn_home=$w/home-aux-decl-ngen
mkdir -p "$adn_dir/ws/Parity" "$adn_dir/out" "$adn_dir/bin" "$adn_home/.cache/leap/toolchains"
ln -sfn "$set" "$adn_home/.cache/leap/toolchains/$LEAN_ELAN"
ln -sf "$BIN" "$adn_dir/bin/leap"
adn_detail=$(
  set -euo pipefail
  ws="$adn_dir/ws"
  outd="$adn_dir/out"
  LEAP="$adn_dir/bin/leap"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
  cat > "$ws/lakefile.toml" <<'TOML'
name = "auxparity"
defaultTargets = ["Parity"]
[[lean_lib]]
name = "Parity"
TOML

  cat > "$ws/Parity/Base.lean" <<'LEAN'
module
-- Importing Grind.PP before Lean.Elab would register AC before Cutsat if startup roots were not loaded first.
meta import Lean.Meta.Tactic.Grind.PP
public section
inductive Tag | a | b | c | d | e | f | g | h | i | j
@[expose] public def tagVal : Tag → Tag → Nat
  | .a, .a => 1
  | .b, .b => 2
  | _, _ => 3

@[inline, expose, implicit_reducible]
public def assembleLike (a : ByteArray) (i : Nat) (h : i + 1 < a.size) : Nat :=
  let b0 := a[i]
  let b1 := a[i + 1]
  b0.toNat + b1.toNat
where finally
  omega

-- Multi-field constructor: injEq must use Lean.injEq_helper matching stock.
inductive TwoField | mk (a b : Nat)

-- Public module function with a get_elem_tactic mvar unified by outParam synthesis.
@[expose] public def getElemOutParam (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat :=
  xs[i]
LEAN

  cat > "$ws/Parity/Checks.lean" <<'LEAN'
import Parity.Base
import Lean
open Lean

-- 1. Private auxLemmasExt reuse across defs (MData-preserving AuxLemma.ty)
def reuse1 (n : Nat) (h : n < 5) : Nat :=
  if h2 : n < 10 then n else by exfalso; omega

def reuse2 (n : Nat) (h : n < 5) : Nat :=
  if h2 : n < 10 then n + 1 else by exfalso; omega

-- 2. Command-level auxDeclNGen parity across structure, local elab, theorem, def, inductive
def showCmdIdx (tag : String) : Elab.Command.CommandElabM Unit := do
  let s ← Elab.Command.liftCoreM do return (← get).auxDeclNGen.idx
  IO.println s!"CMDIDX {tag}={s}"

#eval showCmdIdx "0_start"
structure Pair where
  x : Nat := 1
  y : Nat := 2
#eval showCmdIdx "1_struct"
local elab "id_syn" x:term : term => Elab.Term.elabTerm x none
#eval showCmdIdx "2_local_elab"
theorem pair_x : id_syn (Pair.mk 1 2).x = 1 := rfl
#eval showCmdIdx "3_thm"
def inc (n : Nat) : Nat := n + 1
#eval showCmdIdx "4_def"
inductive Two | a | b
#eval showCmdIdx "5_ind"

-- 3. Imported matcher splitter realization (_sparseCasesOn_3, _5, _7) + cross-branch replay in sibling theorems
theorem tag_thm1 (x y : Tag) (ha : x ≠ .a) (hb : x ≠ .b) : tagVal x y = 3 := by
  unfold tagVal
  split <;> simp_all

theorem tag_thm2 (x y : Tag) (ha : x ≠ .a) (hb : x ≠ .b) : tagVal x y = 3 := by
  unfold tagVal
  split <;> simp_all

-- 3b. local elab containing let rec (must not leak extra auxDeclNGen increment)
local elab "id_rec" x:term : term => do
  let rec go (e : Expr) : Elab.Term.TermElabM Expr := pure e
  go (← Elab.Term.elabTerm x none)
#eval showCmdIdx "6_local_elab_letrec"
theorem id_rec_ok : id_rec (1 : Nat) = 1 := rfl

-- 3c. theorem ... where ... with inner match + split
theorem where_match_thm (x : Option Nat) : (match x with | none => 0 | some n => n + 1) ≥ 0 :=
  helper x
where
  helper : (x : Option Nat) → (match x with | none => 0 | some n => n + 1) ≥ 0
  | none => Nat.zero_le _
  | some _ => Nat.zero_le _

-- 3d. simp dischargeDefault? restores caller zeta for let-bound discriminants
def optFlag (b : Bool) : Nat := match b with | true => 1 | false => 2
theorem let_discr_simp (b : Bool) (h : b = true) :
    (let k := b; optFlag k) = 1 := by
  simp only [optFlag, h]

-- 3e. Grind solver registration order matches stock (Cutsat before AC even though Parity.Base imports Grind.PP)
#eval show IO Unit from do
  IO.println s!"GRIND_SOLVERS ring={Meta.Grind.Arith.CommRing.ringExt.id} cutsat={Meta.Grind.Arith.Cutsat.cutsatExt.id} linear={Meta.Grind.Arith.Linear.linearExt.id} ac={Meta.Grind.AC.acExt.id} bv={Meta.Grind.BVDecide.bvExt.id} order={Meta.Grind.Order.orderExt.id}"

-- 3f. TwoField.mk.injEq uses Lean.injEq_helper matching stock
#eval show MetaM Unit from do
  let env ← getEnv
  let some ci := env.find? ``TwoField.mk.injEq | throwError "missing TwoField.mk.injEq"
  let hasHelper := ci.getUsedConstantsAsSet.contains ``Lean.injEq_helper
  IO.println s!"INJEQ_HELPER={hasHelper}"

-- 4. Dump every non-_eval declaration name from both Parity.Base and Parity.Checks
#eval show MetaM Unit from do
  let env ← getEnv
  let mut ns : Array String := #[]
  if let some idx := env.getModuleIdx? `Parity.Base then
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let s := n.toString
      if !s.startsWith "_eval" then ns := ns.push s!"BASE\t{s}"
  for (n, _) in env.constants.map₂.toList do
    let s := n.toString
    if !s.startsWith "_eval" then ns := ns.push s!"CHECKS\t{s}"
  for line in ns.qsort (· < ·) do
    IO.println line
LEAN

  cat > "$ws/Parity.lean" <<'LEAN'
import Parity.Checks
LEAN

  if ! (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" build Parity.Base) >"$outd/lake-base.log" 2>&1; then
    echo "lake build Parity.Base failed:"
    cat "$outd/lake-base.log"
    exit 1
  fi
  (cd "$ws" && PATH="$TC:$PATH" "$TC/lake" env "$TC/lean" Parity/Checks.lean) >"$outd/stock.out" 2>"$outd/stock.err"
  # Remove stock .lake artifacts so Leap elaborates both Parity.Base and Parity.Checks from source.
  rm -rf "$ws/.lake"
  (cd "$ws" && HOME="$adn_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" "$LEAP" env lean Parity/Checks.lean) >"$outd/leap.out" 2>"$outd/leap.err"
  if ! cmp -s "$outd/stock.out" "$outd/leap.out"; then
    echo "aux-decl-ngen-parity stdout mismatch"
    diff -u "$outd/stock.out" "$outd/leap.out" || true
    exit 1
  fi
  if [ -s "$outd/leap.err" ]; then
    echo "aux-decl-ngen-parity unexpected stderr: $(cat "$outd/leap.err")"
    exit 1
  fi
  n_base=$(grep -c '^BASE	' "$outd/leap.out")
  n_checks=$(grep -c '^CHECKS	' "$outd/leap.out")
  echo "ok (identical Parity.Base [$n_base decls] + Parity.Checks [$n_checks decls] + 6 command-index probes)"
) 2>&1
adn_rc=$?
row aux-decl-ngen-parity $(( adn_rc == 0 )) "$adn_detail"
rm -rf "$adn_dir" "$adn_home"

# Two concurrent `lake-options` processes on a fresh `frontend-options.json` must both succeed via unique temp files.
foc_dir=$(mktemp -d "${TMPDIR:-/tmp}/leap-foc-XXXXXX")
foc_home=$w/home-foc
mkdir -p "$foc_home/.cache/leap/toolchains"
ln -sfn "$set" "$foc_home/.cache/leap/toolchains/$LEAN_ELAN"
foc_detail=$(
  set -euo pipefail
  export HOME="$foc_home"
  mkdir -p "$foc_dir/ws" "$foc_dir/out"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$foc_dir/ws/lean-toolchain"
  cat > "$foc_dir/ws/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package foc where
@[default_target]
lean_lib Foc where
LEAN
  printf 'def x := 1\n' > "$foc_dir/ws/Foc.lean"
  # Warm the resolver set once, then remove frontend-options.json and race two concurrent lake-options writers.
  "$BIN" lake-options "$foc_dir/ws" Foc > "$foc_dir/out/warm.json"
  for rdir in "$HOME/.cache/leap/resolver"/*; do
    rm -f "$rdir/frontend-options.json" "$rdir"/frontend-options.json.tmp*
  done
  rm -rf "$HOME/.cache/leap/options"
  "$BIN" lake-options "$foc_dir/ws" Foc > "$foc_dir/out/p1.json" 2> "$foc_dir/out/p1.err" &
  pid1=$!
  "$BIN" lake-options "$foc_dir/ws" Foc > "$foc_dir/out/p2.json" 2> "$foc_dir/out/p2.err" &
  pid2=$!
  rc1=0; rc2=0
  wait "$pid1" || rc1=$?
  wait "$pid2" || rc2=$?
  if [ "$rc1" -ne 0 ] || [ "$rc2" -ne 0 ]; then
    echo "concurrent lake-options failed: rc1=$rc1 rc2=$rc2"
    cat "$foc_dir/out/p1.err" "$foc_dir/out/p2.err"
    exit 1
  fi
  cmp -s "$foc_dir/out/p1.json" "$foc_dir/out/p2.json" || { echo "mismatched outputs"; exit 1; }
  found_fe=0
  for rdir in "$HOME/.cache/leap/resolver"/*; do
    [ -f "$rdir/frontend-options.json" ] && found_fe=1
    if compgen -G "$rdir/frontend-options.json.tmp*" >/dev/null; then
      echo "leftover temp files in $rdir"
      exit 1
    fi
  done
  [ "$found_fe" -eq 1 ] || { echo "frontend-options.json not written"; exit 1; }
  echo "ok"
) 2>&1
foc_rc=$?
row frontend-options-concurrent-write $(( foc_rc == 0 )) "$foc_detail"
rm -rf "$foc_dir" "$foc_home"

# Edit-after-stock-build subset target: a stock-converted dependency set whose warmed `parsers-base-*.bin`
# holds a Lean-written parser from one dependency module (`Dep.Parser`) must not panic in `parse::cache::bind`
# when a subsequent single-module build targets a workspace file (`App.PlainOnly`) that does not import it.
slp_dir=$(mktemp -d "${TMPDIR:-/tmp}/leap-slp-XXXXXX")
slp_home=$w/home-slp
mkdir -p "$slp_home/.cache/leap/toolchains"
ln -sfn "$set" "$slp_home/.cache/leap/toolchains/$LEAN_ELAN"
slp_detail=$(
  set -euo pipefail
  export HOME="$slp_home"
  mkdir -p "$slp_dir/dep/Dep" "$slp_dir/app/App"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$slp_dir/dep/lean-toolchain"
  cat > "$slp_dir/dep/lakefile.toml" <<'TOML'
name = "dep"
defaultTargets = ["Dep"]

[[lean_lib]]
name = "Dep"
TOML
  cat > "$slp_dir/dep/Dep/Parser.lean" <<'LEAN'
import Lean
open Lean Parser PrettyPrinter
namespace DepParser
def customParser (p : Parser) : Parser :=
  { fn := fun c s => p.fn c s }
@[combinator_formatter customParser] def customParser.formatter (p : Formatter) : Formatter := p
@[combinator_parenthesizer customParser] def customParser.parenthesizer (p : Parenthesizer) : Parenthesizer := p
@[term_parser] def customTerm : Parser :=
  leading_parser "my_custom_kw " >> customParser termParser
macro_rules
  | `(my_custom_kw $t:term) => `($t)
end DepParser
LEAN
  cat > "$slp_dir/dep/Dep/Plain.lean" <<'LEAN'
namespace DepPlain
def plainVal : Nat := 7
end DepPlain
LEAN
  # Include >= 32 reachable dependency modules so `warm_dependency_set` runs `--startup-only`
  # and compiles `DepParser.customParser` into the shared `parsers-base-*.bin` archive.
  {
    echo "import Dep.Parser"
    echo "import Dep.Plain"
    for i in $(seq -w 1 32); do
      printf 'namespace DepPad%s\ndef padVal : Nat := %d\nend DepPad%s\n' "$i" "$((10#$i))" "$i" > "$slp_dir/dep/Dep/Pad${i}.lean"
      echo "import Dep.Pad${i}"
    done
  } > "$slp_dir/dep/Dep.lean"

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$slp_dir/app/lean-toolchain"
  cat > "$slp_dir/app/lakefile.toml" <<TOML
name = "app"
defaultTargets = ["App"]

[[require]]
name = "dep"
path = "../dep"

[[lean_lib]]
name = "App"
TOML
  cat > "$slp_dir/app/App/UseParser.lean" <<'LEAN'
import Dep
def usedVal : Nat := my_custom_kw 42
LEAN
  cat > "$slp_dir/app/App/PlainOnly.lean" <<'LEAN'
import Dep.Plain
def plainOnlyVal : Nat := DepPlain.plainVal + 1
LEAN
  cat > "$slp_dir/app/App.lean" <<'LEAN'
import App.UseParser
import App.PlainOnly
LEAN

  # Build stock .oleans for the dependency package via Lake.
  (cd "$slp_dir/app" && PATH="$TC:$PATH" "$TC/lake" build Dep) > "$slp_dir/lake.log" 2>&1
  # Full leap build: converts Dep (35 modules) from stock .oleans, warms parsers-base-*.bin with
  # DepParser.customParser via `--startup-only`, and builds App.
  (cd "$slp_dir/app" && LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$slp_dir/leap-full.log" 2>&1
  parsers_base=$(grep -l -a 'my_custom_kw' "$HOME/.cache/leap/snapshots"/*/parsers-base-*.bin 2>/dev/null | head -n 1 || true)
  [ -n "$parsers_base" ] || { echo "expected warmed parsers-base-*.bin containing my_custom_kw after full build"; exit 1; }
  parsers_ino=$(stat -c '%i:%s:%Y' "$parsers_base")
  run_checking_open() {
    local target_file=$1 expected_ino=$2 out_log=$3; shift 3
    python3 - "$target_file" "$out_log" "$BIN" "$@" <<'PY'
import ctypes, os, select, subprocess, sys
target, out_log, bin_path, cmd_args = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
libc = ctypes.CDLL("libc.so.6", use_errno=True)
IN_OPEN = 0x00000020
IN_NONBLOCK = 0x00000800
fd = libc.inotify_init1(IN_NONBLOCK)
assert fd >= 0, f"inotify_init1 failed: {ctypes.get_errno()}"
wd = libc.inotify_add_watch(fd, os.fsencode(target), IN_OPEN)
assert wd >= 0, f"inotify_add_watch failed: {ctypes.get_errno()}"
try:
    with open(out_log, "wb") as logf:
        proc = subprocess.Popen(["bash", "-c", 'exec -a leap "$0" "$@"', bin_path, *cmd_args], stdout=logf, stderr=subprocess.STDOUT)
        opened = False
        while True:
            rc = proc.poll()
            if select.select([fd], [], [], 0.05 if rc is None else 0)[0]:
                data = os.read(fd, 4096)
                if data:
                    opened = True
            if rc is not None:
                break
        if rc != 0:
            sys.stderr.write(open(out_log, "r", errors="replace").read())
            sys.exit(rc)
        if not opened:
            sys.stderr.write(f"build did not open warmed parsers-base archive {target}\n")
            sys.exit(1)
finally:
    os.close(fd)
PY
    [ "$(stat -c '%i:%s:%Y' "$target_file")" = "$expected_ino" ] || { echo "parsers-base archive metadata changed during $out_log"; exit 1; }
  }
  # 1. Edit App/PlainOnly.lean (does not import Dep.Parser) and run full default `leap build` (1 uncached module).
  printf '\n-- comment edit 1\n' >> "$slp_dir/app/App/PlainOnly.lean"
  (cd "$slp_dir/app" && LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    run_checking_open "$parsers_base" "$parsers_ino" "$slp_dir/leap-default-edit.log" build)
  # 2. Edit App/PlainOnly.lean again and rebuild explicit subset target `App.PlainOnly`.
  printf '\n-- comment edit 2\n' >> "$slp_dir/app/App/PlainOnly.lean"
  (cd "$slp_dir/app" && LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    run_checking_open "$parsers_base" "$parsers_ino" "$slp_dir/leap-plain.log" build App.PlainOnly)
  # 3. Also edit App/UseParser.lean (which DOES use DepParser.customParser) and rebuild it.
  printf '\n-- comment edit 3\n' >> "$slp_dir/app/App/UseParser.lean"
  (cd "$slp_dir/app" && LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    run_checking_open "$parsers_base" "$parsers_ino" "$slp_dir/leap-use.log" build App.UseParser)
  echo "ok"
) 2>&1
slp_rc=$?
row stock-dep-subset-lean-parser $(( slp_rc == 0 )) "$slp_detail"
rm -rf "$slp_dir" "$slp_home"

# Canonical external dependency startup roots:
# 1. Single-target builds over a shared dependency set reuse the warmed `startup/` cache without creating new entries.
# 2. Competing macro/elaborator handlers preserve the target's effective import order even when leaf traversal reverses image order.
# 3. Cross-module IR name collisions between unrelated dependencies fall back cleanly to target-scoped roots for a B-only target.
# 4. Unrelated precompiled dependencies in the shared set do not install or run their native constructors for targets that do not import them.
cdsr_dir=$(mktemp -d "${TMPDIR:-/tmp}/leap-cdsr-XXXXXX")
cdsr_home=$w/home-cdsr
mkdir -p "$cdsr_home/.cache/leap/toolchains"
ln -sfn "$set" "$cdsr_home/.cache/leap/toolchains/$LEAN_ELAN"
cdsr_detail=$(
  set -euo pipefail
  export HOME="$cdsr_home"
  mkdir -p "$cdsr_dir/dep/Dep" "$cdsr_dir/dep/c" "$cdsr_dir/app/App"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$cdsr_dir/dep/lean-toolchain"
  cat > "$cdsr_dir/dep/c/ctor.c" <<'C'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
__attribute__((constructor)) static void cdsr_predep_ctor(void) {
    const char *p = getenv("CDSR_PREDEP_MARKER");
    if (p && *p) {
        FILE *f = fopen(p, "a");
        if (f) {
            fputs("loaded\n", f);
            fclose(f);
        }
    }
}
uint32_t cdsr_predep_val(void) { return 99; }
C
  cat > "$cdsr_dir/dep/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package dep

target ctor.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "ctor.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "ctor.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

lean_lib Dep where
  globs := #[.submodules `Dep]

lean_lib PreDep where
  precompileModules := true
  moreLinkObjs := #[ctor.o]
LEAN
  cat > "$cdsr_dir/dep/Dep/Plain.lean" <<'LEAN'
namespace DepPlain
def plainVal : Nat := 7
end DepPlain
LEAN
  cat > "$cdsr_dir/dep/Dep/Common.lean" <<'LEAN'
syntax "cdsr_comp_val" : term
LEAN
  cat > "$cdsr_dir/dep/Dep/CompA.lean" <<'LEAN'
import Dep.Common
macro_rules
  | `(cdsr_comp_val) => `(1)
LEAN
  cat > "$cdsr_dir/dep/Dep/CompB.lean" <<'LEAN'
import Dep.Common
macro_rules
  | `(cdsr_comp_val) => `(2)
LEAN
  cat > "$cdsr_dir/dep/Dep/CompZ.lean" <<'LEAN'
import Dep.CompA
def fromCompZ : Nat := 10
LEAN
  cat > "$cdsr_dir/dep/Dep/CollideA.lean" <<'LEAN'
import Lean
namespace SharedMeta
def answer : Nat := 1
end SharedMeta
LEAN
  cat > "$cdsr_dir/dep/Dep/CollideB.lean" <<'LEAN'
import Lean
open Lean Elab Term
namespace SharedMeta
def answer : Nat := 2
elab "cdsr_collide_answer" : term => return mkNatLit answer
end SharedMeta
LEAN
  cat > "$cdsr_dir/dep/Dep/CollideInitA.lean" <<'LEAN'
import Lean
open Lean Elab Term
namespace SharedInit
def val : Nat := 41
elab "cdsr_init_a_val" : term => return mkNatLit val
end SharedInit
LEAN
  cat > "$cdsr_dir/dep/Dep/CollideInitB.lean" <<'LEAN'
namespace SharedInit
def mkVal : IO Nat := pure 99
initialize val : Nat ← mkVal
end SharedInit
LEAN
  cat > "$cdsr_dir/dep/Dep/LoneExport.lean" <<'LEAN'
namespace DepLone
@[export cdsr_lone_export_sym]
def loneImpl (_ : Unit) : Nat := 123
end DepLone
LEAN
  cat > "$cdsr_dir/dep/Dep/Hidden.lean" <<'LEAN'
namespace DepHidden
initialize hiddenRan : Unit ← do
  if let some p ← IO.getEnv "CDSR_HIDDEN_MARKER" then
    IO.FS.writeFile p "ran\n"
def hiddenVal : Nat := 55
end DepHidden
LEAN
  cat > "$cdsr_dir/dep/PreDep.lean" <<'LEAN'
namespace PreDep
@[extern "cdsr_predep_val"]
opaque preVal : Unit → UInt32
end PreDep
LEAN
  # Pad >= 32 dependency modules so `warm_dependency_set` warms the canonical external prefix.
  {
    echo "import Dep.Plain"
    for i in $(seq -w 1 32); do
      printf 'namespace DepPad%s\ndef padVal : Nat := %d\nend DepPad%s\n' "$i" "$((10#$i))" "$i" > "$cdsr_dir/dep/Dep/Pad${i}.lean"
      echo "import Dep.Pad${i}"
    done
  } > "$cdsr_dir/dep/Dep/PadAll.lean"

  printf '%s\n' "$LEAN_TOOLCHAIN" > "$cdsr_dir/app/lean-toolchain"
  cat > "$cdsr_dir/app/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package app

require dep from "../dep"

@[default_target]
lean_lib App where
  globs := #[.submodules `App]
LEAN
  cat > "$cdsr_dir/app/App/Plain.lean" <<'LEAN'
import Dep.PadAll
def appPlain : Nat := DepPlain.plainVal + 1
LEAN
  cat > "$cdsr_dir/app/App/Competing.lean" <<'LEAN'
import Dep.CompA
import Dep.CompB
theorem competing_wins : cdsr_comp_val = 2 := rfl
LEAN
  cat > "$cdsr_dir/app/App/UseZ.lean" <<'LEAN'
import Dep.CompZ
def appUseZ : Nat := fromCompZ
LEAN
  cat > "$cdsr_dir/app/App/UseA.lean" <<'LEAN'
import Dep.CollideA
def appUseA : Nat := SharedMeta.answer
LEAN
  cat > "$cdsr_dir/app/App/OnlyB.lean" <<'LEAN'
import Dep.CollideB
theorem collide_b_wins : cdsr_collide_answer = 2 := rfl
LEAN
  cat > "$cdsr_dir/app/App/OnlyInitA.lean" <<'LEAN'
import Dep.CollideInitA
theorem collide_init_a_ok : cdsr_init_a_val = 41 := rfl
LEAN
  cat > "$cdsr_dir/app/App/UseInitB.lean" <<'LEAN'
import Dep.CollideInitB
def useInitB : Nat := SharedInit.val
LEAN
  cat > "$cdsr_dir/app/App/UseLoneExport.lean" <<'LEAN'
import Dep.LoneExport
def useLoneExport : Nat := DepLone.loneImpl ()
LEAN
  cat > "$cdsr_dir/app/App/UseHidden.lean" <<'LEAN'
import Dep.Hidden
def useHidden : Nat := DepHidden.hiddenVal
LEAN
  cat > "$cdsr_dir/app/App/WsShadow.lean" <<'LEAN'
import Dep.Plain
import Lean
open Lean Elab Term
namespace SharedMeta
def answer : Nat := 77
elab "cdsr_ws_shadow_answer" : term => return mkNatLit answer
end SharedMeta
LEAN
  cat > "$cdsr_dir/app/App/WsShadowUse.lean" <<'LEAN'
import App.WsShadow
theorem ws_shadow_wins : cdsr_ws_shadow_answer = 77 := rfl
LEAN
  cat > "$cdsr_dir/app/App/WsLoneExtern.lean" <<'LEAN'
import Dep.Plain
namespace WsLone
@[extern "cdsr_lone_export_sym"]
opaque missingSym : Unit → Nat
def runMissing : Nat := missingSym ()
end WsLone
LEAN
  cat > "$cdsr_dir/app/App/UsesPre.lean" <<'LEAN'
import PreDep
def appUsesPre : UInt32 := PreDep.preVal ()
LEAN

  marker="$cdsr_dir/predep.marker"
  cdsr_build() {
    local log=$1 target=$2; shift 2
    local args=(build --no-olean)
    [ -z "$target" ] || args+=("$target")
    if ! (cd "$cdsr_dir/app" && "$@" "$BIN" "${args[@]}") > "$log" 2>&1; then
      tail -n 40 "$log"
      return 1
    fi
  }
  # Full build: packs and warms the shared external dependency set (all Dep.* + PreDep).
  cdsr_build "$cdsr_dir/leap-full.log" "" env LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  startup_before=$(ls -1 "$HOME/.cache/leap/startup" | sort)
  [ -n "$startup_before" ] || { echo "expected warmed startup/ entry after full build"; exit 1; }

  # 1 & 4. Edit App.Plain (does not import PreDep or CollideB): must reuse canonical startup/ cache
  # and must NOT load PreDep's native library constructor.
  rm -f "$marker"
  printf '\n-- edit plain\n' >> "$cdsr_dir/app/App/Plain.lean"
  cdsr_build "$cdsr_dir/leap-plain.log" App.Plain env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  startup_after_plain=$(ls -1 "$HOME/.cache/leap/startup" | sort)
  if [ "$startup_before" != "$startup_after_plain" ]; then
    echo "App.Plain created a new startup/ cache entry instead of reusing the canonical dependency set cache"
    diff -u <(printf '%s\n' "$startup_before") <(printf '%s\n' "$startup_after_plain") || true
    exit 1
  fi
  if [ -e "$marker" ]; then
    echo "App.Plain unexpectedly loaded unrelated precompiled dependency PreDep"
    exit 1
  fi

  # 2. Edit App.Competing (imports CompA then CompB while CompZ imports CompA): CompB's macro must win
  # AND reuse the canonical startup/ cache without fallback.
  printf '\n-- edit competing\n' >> "$cdsr_dir/app/App/Competing.lean"
  cdsr_build "$cdsr_dir/leap-competing.log" App.Competing env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  startup_after_comp=$(ls -1 "$HOME/.cache/leap/startup" | sort)
  if [ "$startup_before" != "$startup_after_comp" ]; then
    echo "App.Competing created a new startup/ cache entry instead of reusing the canonical dependency set cache"
    exit 1
  fi
  if [ -e "$marker" ]; then
    echo "App.Competing unexpectedly loaded unrelated precompiled dependency PreDep"
    exit 1
  fi

  # 3. Edit App.OnlyB (imports CollideB, not CollideA): must fall back from canonical roots on the
  # cross-module IR collision and execute CollideB's body (answer = 2).
  printf '\n-- edit onlyb\n' >> "$cdsr_dir/app/App/OnlyB.lean"
  cdsr_build "$cdsr_dir/leap-onlyb.log" App.OnlyB env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  if [ -e "$marker" ]; then
    echo "App.OnlyB unexpectedly loaded unrelated precompiled dependency PreDep"
    exit 1
  fi

  # 3b. Edit App.OnlyInitA (imports CollideInitA where CollideInitB later attaches [init] to the same name):
  # must fall back and evaluate CollideInitA's normal nullary declaration (41) instead of treating it uninitialized.
  printf '\n-- edit onlyinita\n' >> "$cdsr_dir/app/App/OnlyInitA.lean"
  cdsr_build "$cdsr_dir/leap-onlyinita.log" App.OnlyInitA env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  if [ -e "$marker" ]; then
    echo "App.OnlyInitA unexpectedly loaded unrelated precompiled dependency PreDep"
    exit 1
  fi

  # 3c. Edit App.WsShadowUse (imports workspace App.WsShadow defining SharedMeta.answer = 77 over Dep.Plain):
  # must NOT inherit unimported Dep.CollideA's head (1) AND must still reuse the canonical startup/ cache.
  startup_before_ws=$(ls -1 "$HOME/.cache/leap/startup" | sort)
  printf '\n-- edit wsshadow\n' >> "$cdsr_dir/app/App/WsShadowUse.lean"
  cdsr_build "$cdsr_dir/leap-wsshadow.log" App.WsShadowUse env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  if [ -e "$marker" ]; then
    echo "App.WsShadowUse unexpectedly loaded unrelated precompiled dependency PreDep"
    exit 1
  fi
  if [ "$startup_before_ws" != "$(ls -1 "$HOME/.cache/leap/startup" | sort)" ]; then
    echo "App.WsShadowUse created a new startup/ cache entry instead of reusing the canonical dependency set cache"
    exit 1
  fi

  # 3d. Workspace extern whose only @[export] lives in unrelated Dep.LoneExport must NOT resolve to Dep.LoneExport.
  cat > "$cdsr_dir/app/App/WsLoneUse.lean" <<'LEAN'
import App.WsLoneExtern
#eval WsLone.runMissing
LEAN
  if (cd "$cdsr_dir/app" && LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build --no-olean App.WsLoneUse) > "$cdsr_dir/leap-lone.log" 2>&1; then
    echo "App.WsLoneUse unexpectedly resolved extern from unrelated Dep.LoneExport:"
    cat "$cdsr_dir/leap-lone.log"
    exit 1
  fi
  if ! grep -q 'missing primitive WsLone\.missingSym' "$cdsr_dir/leap-lone.log"; then
    echo "App.WsLoneUse failed for unexpected reason:"
    cat "$cdsr_dir/leap-lone.log"
    exit 1
  fi
  rm -f "$cdsr_dir/app/App/WsLoneUse.lean"

  # 3e. Dynamic Lean.importModules on an unrelated dependency (Dep.Hidden) with an observable initialize action
  # must fail with "not loaded in this process" and must NOT run or silently skip Dep.Hidden's initializer.
  hidden_marker="$cdsr_dir/hidden.marker"
  rm -f "$hidden_marker"
  cat > "$cdsr_dir/app/App/DynImportHidden.lean" <<'LEAN'
import Dep.Plain
import Lean
open Lean
#eval show IO Unit from do
  enableInitializersExecution
  let _ ← importModules (loadExts := true) #[{ module := `Dep.Hidden }] {}
LEAN
  if (cd "$cdsr_dir/app" && CDSR_HIDDEN_MARKER="$hidden_marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build --no-olean App.DynImportHidden) > "$cdsr_dir/leap-dynhidden.log" 2>&1; then
    echo "App.DynImportHidden unexpectedly succeeded importing masked Dep.Hidden:"
    cat "$cdsr_dir/leap-dynhidden.log"
    exit 1
  fi
  if ! grep -q 'Dep\.Hidden is not loaded in this process' "$cdsr_dir/leap-dynhidden.log"; then
    echo "App.DynImportHidden failed for unexpected reason:"
    cat "$cdsr_dir/leap-dynhidden.log"
    exit 1
  fi
  if [ -e "$hidden_marker" ]; then
    echo "App.DynImportHidden unexpectedly ran Dep.Hidden initializer"
    exit 1
  fi
  rm -f "$cdsr_dir/app/App/DynImportHidden.lean"

  # 4b. Positive check: editing App.UsesPre (which DOES import PreDep) loads PreDep's native library.
  printf '\n-- edit usespre\n' >> "$cdsr_dir/app/App/UsesPre.lean"
  cdsr_build "$cdsr_dir/leap-usespre.log" App.UsesPre env CDSR_PREDEP_MARKER="$marker" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"'
  [ -s "$marker" ] || { echo "App.UsesPre failed to load PreDep native library"; exit 1; }
  echo "ok"
) 2>&1
cdsr_rc=$?
row canonical-dep-startup-roots $(( cdsr_rc == 0 )) "$cdsr_detail"
rm -rf "$cdsr_dir" "$cdsr_home"

# Mixed-build cache stability (#177): a source build of a module in another workspace sharing HOME must not
# invalidate a warm mixed workspace's still-valid stock `.olean` stand-in and its downstream dependents, while
# `--no-olean` explicitly switches to the source build (and stays there), LSP `never` sees no false staleness,
# and deleting the stock `.olean` falls back cleanly to the cached portable source build.
mcs_dir="$w/mixed-cache-stability"
mcs_home="$w/home-mixed-cache-stability"
mcs_home_stale="$w/home-mixed-cache-stability-stale"
rm -rf "$mcs_dir" "$mcs_home" "$mcs_home_stale"
mkdir -p "$mcs_dir/src/MixStab" "$mcs_home/.cache/leap/toolchains" "$mcs_home_stale/.cache/leap/toolchains"
ln -sfn "$set" "$mcs_home/.cache/leap/toolchains/$LEAN_ELAN"
ln -sfn "$set" "$mcs_home_stale/.cache/leap/toolchains/$LEAN_ELAN"
mcs_detail=$(
  set -e
  cat > "$mcs_dir/src/lean-toolchain" <<EOF
$LEAN_TOOLCHAIN
EOF
  cat > "$mcs_dir/src/lakefile.toml" <<'TOML'
name = "mixstab"
defaultTargets = ["MixStab"]
[[lean_lib]]
name = "MixStab"
TOML
  cat > "$mcs_dir/src/MixStab/A.lean" <<'LEAN'
def baseVal (n : Nat) : Nat := n + 10
LEAN
  cat > "$mcs_dir/src/MixStab/B.lean" <<'LEAN'
import MixStab.A
def midVal (n : Nat) : Nat := baseVal n * 2
LEAN
  cat > "$mcs_dir/src/MixStab/C.lean" <<'LEAN'
import MixStab.B
def topVal : Nat := midVal 5
LEAN
  cat > "$mcs_dir/src/MixStab.lean" <<'LEAN'
import MixStab.C
LEAN

  cp -r "$mcs_dir/src" "$mcs_dir/ws_a"
  cp -r "$mcs_dir/src" "$mcs_dir/ws_b"

  # 1. Workspace A has stock `.olean` for MixStab.A only; Leap converts A and builds B, C, MixStab over it.
  (cd "$mcs_dir/ws_a" && "$TC/lake" build MixStab.A) > "$mcs_dir/lake-a.log" 2>&1 || {
    echo "lake build MixStab.A failed:"; cat "$mcs_dir/lake-a.log"; exit 1;
  }
  (cd "$mcs_dir/ws_a" && HOME="$mcs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$mcs_dir/leap-a1.log" 2>&1 || {
    echo "initial leap build in ws_a failed:"; cat "$mcs_dir/leap-a1.log"; exit 1;
  }

  set_hash() { awk -v m="$2" '$1 == m { print $2; exit }' "$1/.lake/leap/set/modules.txt"; }
  status_row() { grep -h "\"module\":\"$2\"" "$1/.lake/leap/build/status.jsonl" | tail -1; }

  art_a_si=$(set_hash "$mcs_dir/ws_a" MixStab.A)
  art_b_on_si=$(set_hash "$mcs_dir/ws_a" MixStab.B)
  [ -n "$art_a_si" ] && [ -n "$art_b_on_si" ] || { echo "missing initial set hashes in ws_a"; exit 1; }
  [[ $(status_row "$mcs_dir/ws_a" MixStab.A) == *'"olean":true'* ]] || { echo "MixStab.A did not convert from stock .olean"; exit 1; }
  grep -q "^MixStab\.A $art_a_si$" "$mcs_dir/ws_a/.lake/leap/set/stand-in-modules.txt" || {
    echo "stand-in-modules.txt missing MixStab.A stand-in"; exit 1;
  }

  # 2. Workspace B (no stock `.olean`, same HOME) builds MixStab.A from source into the shared user cache.
  (cd "$mcs_dir/ws_b" && HOME="$mcs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build MixStab.A) > "$mcs_dir/leap-b1.log" 2>&1 || {
    echo "leap build MixStab.A in ws_b failed:"; cat "$mcs_dir/leap-b1.log"; exit 1;
  }
  art_a_src=$(set_hash "$mcs_dir/ws_b" MixStab.A)
  [ -n "$art_a_src" ] && [ "$art_a_src" != "$art_a_si" ] || {
    echo "expected distinct source-built artifact in ws_b (si=$art_a_si src=$art_a_src)"; exit 1;
  }

  # 3. Edit MixStab/C.lean in Workspace A and run default mixed `leap build`:
  # MixStab.A must stay on its stand-in and MixStab.B must hit the cache instead of rebuilding.
  printf '\ndef topVal2 : Nat := midVal 6\n' >> "$mcs_dir/ws_a/MixStab/C.lean"
  (cd "$mcs_dir/ws_a" && HOME="$mcs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$mcs_dir/leap-a2.log" 2>&1 || {
    echo "incremental leap build in ws_a failed:"; cat "$mcs_dir/leap-a2.log"; exit 1;
  }
  art_a_after=$(set_hash "$mcs_dir/ws_a" MixStab.A)
  art_b_after=$(set_hash "$mcs_dir/ws_a" MixStab.B)
  row_b_after=$(status_row "$mcs_dir/ws_a" MixStab.B)
  [ "$art_a_after" = "$art_a_si" ] || { echo "MixStab.A flipped from $art_a_si to $art_a_after"; exit 1; }
  [ "$art_b_after" = "$art_b_on_si" ] || { echo "MixStab.B hash changed from $art_b_on_si to $art_b_after"; exit 1; }
  [[ "$row_b_after" == *'"cached":true'* ]] || { echo "MixStab.B was rebuilt instead of cached: $row_b_after"; exit 1; }

  # 4. LSP `never` in Workspace A must still see `.lake/leap/set` as up to date with zero errors.
  HOME_NAME=mixed-cache-stability lsp_open mcs-lsp-never "$mcs_dir/ws_a" never MixStab/C.lean || {
    echo "LSP never failed after ws_b source build:"; cat "$out/mcs-lsp-never.log"; exit 1;
  }
  python3 - "$out/mcs-lsp-never.log" <<'PY'
import json, sys
data = json.loads(open(sys.argv[1]).read().splitlines()[-1])
if not data.get("done") or data.get("panicked") or data.get("errors", 1) != 0 or data.get("sawDepBuild"):
    raise SystemExit(f"unexpected LSP result: {data}")
PY

  # 5. Explicit `--no-olean` in Workspace A switches to B's cached portable source build, and a subsequent
  # normal `leap build` stays on the source build (does not flip back to stock `.olean`).
  (cd "$mcs_dir/ws_a" && HOME="$mcs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build --no-olean) > "$mcs_dir/leap-a3-no-olean.log" 2>&1 || {
    echo "--no-olean build in ws_a failed:"; cat "$mcs_dir/leap-a3-no-olean.log"; exit 1;
  }
  art_a_no_olean=$(set_hash "$mcs_dir/ws_a" MixStab.A)
  row_a_no_olean=$(status_row "$mcs_dir/ws_a" MixStab.A)
  [ "$art_a_no_olean" = "$art_a_src" ] || { echo "--no-olean did not switch MixStab.A to $art_a_src (got $art_a_no_olean)"; exit 1; }
  [[ "$row_a_no_olean" == *'"cached":true'* ]] || { echo "--no-olean did not reuse B's cached MixStab.A: $row_a_no_olean"; exit 1; }
  if grep -q '^MixStab\.A ' "$mcs_dir/ws_a/.lake/leap/set/stand-in-modules.txt"; then
    echo "stand-in-modules.txt still listed MixStab.A after --no-olean"; exit 1
  fi
  (cd "$mcs_dir/ws_a" && HOME="$mcs_home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$mcs_dir/leap-a4-sticky.log" 2>&1 || {
    echo "sticky normal build in ws_a failed:"; cat "$mcs_dir/leap-a4-sticky.log"; exit 1;
  }
  art_a_sticky=$(set_hash "$mcs_dir/ws_a" MixStab.A)
  [ "$art_a_sticky" = "$art_a_src" ] || { echo "normal build flipped MixStab.A back from $art_a_src to $art_a_sticky"; exit 1; }
  grep -q 'Workspace modules up to date' "$mcs_dir/leap-a4-sticky.log" || {
    echo "expected fully cached build after --no-olean stickiness"; cat "$mcs_dir/leap-a4-sticky.log"; exit 1;
  }

  # 6. Deleting Workspace C's stock `.olean` while B's portable source build exists falls back cleanly to B's cached artifact.
  cp -r "$mcs_dir/src" "$mcs_dir/ws_c"
  cp -r "$mcs_dir/src" "$mcs_dir/ws_d"
  (cd "$mcs_dir/ws_c" && "$TC/lake" build MixStab.A) > "$mcs_dir/lake-c.log" 2>&1 || {
    echo "lake build MixStab.A in ws_c failed:"; cat "$mcs_dir/lake-c.log"; exit 1;
  }
  (cd "$mcs_dir/ws_c" && HOME="$mcs_home_stale" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$mcs_dir/leap-c1.log" 2>&1 || {
    echo "initial leap build in ws_c failed:"; cat "$mcs_dir/leap-c1.log"; exit 1;
  }
  art_c_si=$(set_hash "$mcs_dir/ws_c" MixStab.A)
  (cd "$mcs_dir/ws_d" && HOME="$mcs_home_stale" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build MixStab.A) > "$mcs_dir/leap-d1.log" 2>&1 || {
    echo "leap build MixStab.A in ws_d failed:"; cat "$mcs_dir/leap-d1.log"; exit 1;
  }
  art_c_src=$(set_hash "$mcs_dir/ws_d" MixStab.A)
  rm -f "$mcs_dir/ws_c/.lake/build/lib/lean/MixStab/A.olean"
  (cd "$mcs_dir/ws_c" && HOME="$mcs_home_stale" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build) > "$mcs_dir/leap-c2.log" 2>&1 || {
    echo "fallback leap build in ws_c failed:"; cat "$mcs_dir/leap-c2.log"; exit 1;
  }
  art_c_fallback=$(set_hash "$mcs_dir/ws_c" MixStab.A)
  row_c_fallback=$(status_row "$mcs_dir/ws_c" MixStab.A)
  [ "$art_c_fallback" = "$art_c_src" ] || { echo "deleted stock .olean did not fall back to $art_c_src (got $art_c_fallback)"; exit 1; }
  [[ "$row_c_fallback" == *'"cached":true'* ]] || { echo "deleted stock .olean fallback did not hit cached portable artifact: $row_c_fallback"; exit 1; }
  echo "ok"
) 2>&1
mcs_rc=$?
row mixed-cache-stability $(( mcs_rc == 0 )) "$mcs_detail"
rm -rf "$mcs_dir" "$mcs_home" "$mcs_home_stale"
