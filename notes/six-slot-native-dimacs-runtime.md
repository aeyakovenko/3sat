# Prove an exponential native DIMACS runtime bound for two zero-marker STORE schedules

This follows Anatoly Yakovenko’s six-instruction RAM model and ALSS-ASLS
arithmetic refinement. The standalone patch is based on upstream
`2a9e4ca3fd55fa41996ee1182f06c7108de4f34a`, after `4f7c4b6` integrated
the kernel-verified contribution from PR #3. The two upstream Lean
dependencies are byte-identical to those at the original Batch 11 pin
`5fe4f59`. This patch adds a runtime result for a separate subfamily.

## Result

```lean
theorem noPolynomialNativeDIMACS (g : Program) (k C degree threshold : Nat)
    (hk : 0 < k) : ¬ PolynomialRAMCorrect g k C degree threshold
```

The theorem quantifies over every coefficient, degree, and eventual
threshold. For the concrete paired DIMACS files, both correctly
terminating runs require more than
\(2^{\lfloor 2^{w(N)}/(2k)\rfloor+1}\) native instructions once
\(2^{w(N)}\ge16k+32\). The encoded bit length is \(N\) and upstream's
native width is \(w(N)=16\lceil\log_2(N+2)/16\rceil\).

The proof parses the exact padded ASCII byte strings into proper 3-CNF,
proves their opposite SAT semantics and single packed-word edit, checks
that each continuing timed turn agrees with upstream `stepDual`, and
extracts the first verdict from the addressed LOAD history. The
binary-carry argument prevents a differing reply through the certified
horizon. The parser and execution refinements are proved in Lean.

## Scope

LOAD entry, zero cursor and raw registers, simple six-vertex cycle with
two on-cycle branch sites and direct terminal edges, cursor self-STORE,
raw STORE of zero, and fixed \(p\gets(x-k)\bmod 2^{w(N)}\) for \(k>0\).

| Operand key | Schedule |
|---|---|
| `(alssPX,p,c,x,c,sub)` | `alssPX` |
| `(alssPX,p,c,c,x,rsub)` | `alssPX` |
| `(asls,p,c,x,c,sub)` | `aslsLSAS` |
| `(asls,p,c,c,x,rsub)` | `aslsLSAS` |

The `asls` keys are covered only for the displayed representative.
The bound concerns runtime. Unrestricted correctness and the other
entries, schedules, and parameter values remain open. The working
unrestricted-correctness ledger stays at 104.

## Reproduce

From the PR checkout with Lean 4.19.0 and Python 3:

```sh
python3 tools/check_six_slot_native_carry.py
# Or pass --lake /path/to/lean-4.19.0/bin/lake
```

The script builds the five new proof modules and two upstream dependencies
in a temporary Lake package with warnings as errors. It checks the
reported dependencies against an allowlist and checks the exact output
of the final theorem's `#print axioms`.

```text
'SixSlotNativeCarry.NativeRAM.noPolynomialNativeDIMACS' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
Verified final theorem and checked all reported axiom dependencies.
```

The proof uses no `sorry`, `native_decide`, native FFI or custom axioms.
The checker uses Python's standard library and invokes Lean/Lake.

The original [Batch 11 evidence and 28-test run](https://github.com/Dolaporr/3sat/tree/0418ddce24714960d3a5af45c1af8b80c59eabe2/audits/alss_asls_engine/batch11-results)
remain in the research checkout. The standalone PR build above was run anew.
