# Verification record

Local runs on 14 December 2026 used Lean 4.35.0 on Linux x86-64.
The [version record](versions.txt) includes the exact compiler, Lake
and Mathlib revisions. The root [configuration](../comparator.json) checks
`Commutators.witness_bound` and `Commutators.upper_bound`.

## What was checked

| Check | Result and output |
| --- | --- |
| Fresh project build with pinned dependency caches | [Passed](build.txt). The only two warnings come from deliberate reference holes in `Challenge.lean` |
| Statements and transitive axiom dependencies | [32 declarations](axioms.txt), including both targets. Each reports exactly `propext`, `Classical.choice`, `Quot.sound` |
| Supplementary source scan and report check | [Passed](audit.txt) for the 24 files in the local proof development and the two separate reference holes |
| Standard sandbox launch on this host | [Failed before comparison](sandbox.txt). Bubblewrap could not create the mount point at `/root` on a read-only filesystem |
| Comparator on the fresh build, local sandbox disabled | [Accepted both targets](comparator.txt) with the default Lean kernel |
| Comparator with the bundled additional checkers, local sandbox disabled | [Accepted](paranoid.txt) with Lean paranoid, lean4lean, NanoDa, con-leche, con-ron and the default Lean kernel |
| Metadata | [v0.4 schema](schema.txt) and [selected Palomar checks](metadata.txt) passed |
| GitHub workflow definitions | [Local checks](workflow.txt) passed for actionlint, Bash syntax, trigger configuration and the cache command |

The reference module imports only Mathlib. The solutions depend on the
separate implementation of `cost` and `m`. The two reference holes never
enter the proof dependency graph. Comparator checks the exported declarations,
including their dependencies, against the independently reviewed reference
and the three-axiom allowlist. The proof uses no native computation oracle.
A source scan is only a supplementary check.

## Commands and reproducibility

Run the following from the root of a fresh checkout. The build recorded
above started with an empty project build directory and reused cached
dependencies at the manifest revisions. The second local checkout was
created with `git checkout-index` and shared only the dependency directory.
The proof and reference sources, configurations, manifest and toolchain
were compared byte for byte.

```bash
export LEAN_NUM_THREADS=2
bash scripts/fetch_cache.sh
lake build
lake env lean Axioms.lean
python3 scripts/audit.py verification/axioms.txt
bash scripts/compare.sh
```

The Python command above checks the committed report. To check a new
report, use `lake env lean Axioms.lean > current-axioms.txt` followed by
`python3 scripts/audit.py current-axioms.txt`.

The comparison script runs `lake comparator --config=comparator.json`
with its standard Linux sandbox. On a suitable Linux host, the corresponding
extended check is

```bash
lake comparator --config=comparator.json --paranoid
```

**Local isolation limitation.** This host could not start that nested
sandbox. For this locally authored project the following two commands
were run, the first on the clean rebuild and the second on the development
checkout. Both commands built and exported the named modules themselves.
The logs retain the tool's warning and the recorded process exit status.

```bash
lake comparator --config=comparator.json --inadvisably-no-sandbox
lake comparator --config=comparator.json --inadvisably-no-sandbox --paranoid
```

Disabling the sandbox removes process isolation for Lake, the build and
the exporter. Do not use this flag for untrusted projects. These are local
kernel and statement checks, with no claim of an isolated build. The GitHub
workflow uses the sandbox and has no unsandboxed fallback.

The two local comparisons generated the following identical SHA-256
digests for their corresponding temporary exports, measured with
`sha256sum`. The exports themselves are regenerated from source.

| Export | SHA-256 |
| --- | --- |
| Challenge | `20b23b0e1cd0aeb2dd84d2c9a541bf7f8dcc5e571dc0245d64830c709b86f9d7` |
| Solution | `24449a2aed55d3de05d2380db33157626f44a68ea23bb1a8103b43d2ea05ef55` |

For the checked inputs in this revision, run
`sha256sum -c verification/inputs.sha256`. For the selected Palomar checks,
the [metadata script](../scripts/check_metadata.py) gives the checkout
and dependency commands for the pinned upstream verifier. Run it with
the local verifier directory as its only argument. The schema log records
the versioned schema URL and the Python validation command.

## Numerical bounds

The project uses proof-producing arithmetic tactics including `norm_num`,
`linarith`, `nlinarith`, `ring`, `positivity` and `omega`. For example,
[Scale.lean](../Commutators/Scale.lean) checks
$256(3/4)^{20}\le1$ by exact arithmetic and proves the ceiling and
logarithm estimates for every admissible real tolerance.
[Bounds.lean](../Commutators/Bounds.lean) sums the geometric row bounds,
and [Endpoints.lean](../Commutators/Endpoints.lean) proves the exponential
bound for the coordinate changes. All these proof terms contribute to the
checked theorems.

## Scope of the evidence

The included [AI reviews](../automation/provenance.md) compare Lean with
the mathematical source and discuss clarity. Comparator checks Lean
against Lean. It does not interpret the TeX. The checks do not claim a
human referee report, a GitHub-hosted run, full Palomar verification,
licence detection, Verso rendering, registry submission or registration.
