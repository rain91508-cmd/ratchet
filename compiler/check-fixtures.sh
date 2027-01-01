#!/usr/bin/env bash
# Driver fixtures: each crate under compiler/fixtures/ is a model the
# syntactic layer accepts (or a clean model); the driver must reject
# the impure ones with a named error and accept the clean one.
set -uo pipefail
cd "$(dirname "$0")/.."

fail=0
run_fixture() {
    local name="$1" expect="$2" needle="$3"
    # Cargo does not track wrapper-binary changes; force a recheck.
    touch "compiler/fixtures/$name/src/lib.rs"
    local out
    out="$(compiler/check.sh --manifest-path "compiler/fixtures/$name/Cargo.toml" 2>&1)"
    local code=$?
    if [ "$expect" = "reject" ]; then
        if [ $code -eq 0 ]; then
            echo "FAIL $name: driver accepted, expected rejection"
            fail=1
        elif ! grep -qF "$needle" <<<"$out"; then
            echo "FAIL $name: rejected but message lacks '$needle'"
            echo "$out" | grep -E "^error" | head -5
            fail=1
        else
            echo "ok   $name: rejected ($needle)"
        fi
    else
        if [ $code -ne 0 ]; then
            echo "FAIL $name: driver rejected a clean model"
            echo "$out" | tail -20
            fail=1
        else
            echo "ok   $name: accepted"
        fi
    fi
}

run_fixture clean-model       accept ""
run_fixture clean-batch       accept ""
run_fixture clean-helper      accept ""
run_fixture alias-refcell     reject "interior-mutability storage"
run_fixture foreign-struct    reject "interior-mutability storage"
run_fixture impure-add        reject "static"
run_fixture impure-drop       reject "static"
run_fixture impure-clone      reject "static"
run_fixture whitelisted-name  reject "static"
run_fixture impure-index      reject "static"
run_fixture pure-static-bypass reject "static"
run_fixture alias-refcell-local reject "temporary of type"
run_fixture local-struct-vec  reject "temporary of type"
run_fixture vec-local         reject "temporary of type"
run_fixture clean-temporaries accept ""
run_fixture unchecked-arithmetic reject "unchecked plain-integer arithmetic"
run_fixture overflow-calls    reject "unchecked plain-integer arithmetic"
run_fixture embedded-component reject "embedded component"
run_fixture direct-handle-read reject "interface-only access"
run_fixture alias-handle-read reject "interface-only access"
run_fixture nested-handle-struct reject "interface-only access"
run_fixture foreign-embedded-component reject "embedded component"
run_fixture clean-hierarchy accept ""
run_fixture clean-constructors accept ""
run_fixture capitalized-function reject "not a constructor"
run_fixture synth-clean       accept ""
run_fixture synth-blackbox    accept ""
run_fixture synth-alias-usize reject "synth subset"
run_fixture synth-float       reject "synth subset"
run_fixture synth-question    reject "synth subset"
run_fixture synth-recursion   reject "recursion"
run_fixture clean-foreign-pure accept ""
run_fixture clean-local-batch-poison accept ""
run_fixture local-batch-escape-box reject "purity"
run_fixture local-batch-escape-vec reject "temporary of type"
run_fixture fake-local-batch-constructor reject "static"
run_fixture synth-char reject "synth subset"
run_fixture synth-str reject "reference type"
run_fixture synth-string reject "heap-owning type"
run_fixture synth-box reject "heap-owning type"
run_fixture synth-vec-storage reject "heap container"
run_fixture synth-match-guard reject "match guard"
run_fixture synth-data-bound reject "data-dependent"
run_fixture foreign-unmarked  reject "unmarked foreign function"
run_fixture clean-const       accept ""
run_fixture clean-interface   accept ""
run_fixture forge-const       reject "Const<T> mint from a runtime value"
run_fixture clean-probe       accept ""
run_fixture probe-read        reject "Probe<T> read in checked code"
run_fixture clean-rw-probe    accept ""
run_fixture probe-force       reject "probe force/release"
run_fixture clean-state-probe accept ""
run_fixture probe-state-read  reject "Probe<T> read in checked code"
run_fixture clean-probe-val   accept ""
run_fixture probe-val-read    reject "Probe<T> read in checked code"
run_fixture clean-ghost       accept ""
run_fixture clean-totality-axiom accept ""
run_fixture ghost-wiring      reject "interface-only access"
run_fixture clean-latency     accept ""
run_fixture clean-const-paths accept ""
run_fixture impure-const-paths reject "impure const initializer"
run_fixture clean-closure     accept ""
run_fixture impure-closure    reject "static"
run_fixture clean-default     accept ""
run_fixture handwritten-default reject "hand-written Default"

if [ $fail -ne 0 ]; then
    echo "driver fixtures: FAILURES"
    exit 1
fi
echo "driver fixtures: all as expected"
