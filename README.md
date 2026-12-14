# Commutators close to the identity

[![Lean build](https://github.com/VjekoKovac/lean-commutators/actions/workflows/lean.yml/badge.svg)](https://github.com/VjekoKovac/lean-commutators/actions/workflows/lean.yml)

Lean 4 formalization by **Vjekoslav Kovač** of the upper bound in
Theorem 1 of *Commutators close to the identity* (14 December 2026).

For every infinite-dimensional complex Hilbert space $H$ and every real
$0<\varepsilon\le 1/2$, there are bounded complex-linear operators
$D,X\in\mathcal B(H)$ such that

$$
\|DX-XD-I\|\le\varepsilon,
\qquad
\|D\|\,\|X\|\le C\log(1/\varepsilon).
$$

One absolute $C>0$ works for all $H$ and $\varepsilon$. All norms are
operator norms and the logarithm is natural. In particular,

$$
m_H(\varepsilon)
=\inf_{\|A-I\|\le\varepsilon}\ \inf_{DX-XD=A}\|D\|\,\|X\|
\le C\log(1/\varepsilon),
$$

with the empty infimum equal to $+\infty$. No separability assumption is
needed. The lower bound and the prescribed-commutator theorem are outside
the scope of this project.

## Read the proof

| Declaration | Result |
| --- | --- |
| [Commutators.witness_bound](Solution.lean) | A single pair satisfies both inequalities |
| [Commutators.upper_bound](Solution.lean) | The upper bound for the nested infimum |
| [Commutators.witnesses](Solution.lean) | The witness bound with the explicit constant `upperConstant` |
| [Commutators.at_scale](Solution.lean) | Error at most $128(n+1)2^{-n}$ and norm product at most $(14+2L)^3(n+1)$ for $n\ge6$, with $L=1000\cdot256^{96}$ |

The [statement comparison](blueprints/statement.md) explains the
quantifiers and the conventions for infima. The [proof guide](blueprints/proof.md)
follows the Lean modules. Two finite recurrences prove stabilization of the
companion powers. A fixed point handles the translation by the identity.
Weighted Hilbert norms then spread a change of coordinates over a cyclic
shift. These steps specialize the argument in Sections 2–4 to the first
theorem.

## Reproduce the checks

Use the release in [lean-toolchain](lean-toolchain) and the committed
[lake-manifest.json](lake-manifest.json). From the repository root on Linux
with Elan, Git, Bash and a working Bubblewrap installation, run

```bash
export LEAN_NUM_THREADS=2
bash scripts/fetch_cache.sh
lake build
lake env lean Axioms.lean
bash scripts/compare.sh
```

[Challenge.lean](Challenge.lean) imports only Mathlib. It has two
deliberate reference proof holes. [Solution.lean](Solution.lean) and
its imports are independent of the Challenge. There are no proof holes
or custom axioms supporting the solution. Both conclusions depend only
on `propext`, `Classical.choice` and `Quot.sound`.

See the [verification record](verification/README.md) for the actual
commands, outputs, local sandbox limitation and scope of each check.
The [Lean build workflow](.github/workflows/lean.yml) runs on pushes,
pull requests and manual dispatch. It records the checked commit and
uploads its own logs.

## Palomar

The root [comparator.json](comparator.json) selects both theorems.
[formalization.yaml](formalization.yaml) gives their statements,
authorship and provenance. The optional
[Palomar mechanical preflight](.github/workflows/palomar.yml) can be
launched manually for a public revision. It calls a pinned verification
workflow and does not create a registry submission. See the
[submission notes](automation/palomar.md).

## Attribution

AI agents generated the Lean development and conducted separate AI
reviews. [Provenance](automation/provenance.md) records their roles and
the adapted Hilbert basis arguments from Jacob (@Jac0xb). See also
[NOTICE](NOTICE) and the [Apache 2.0 license](LICENSE).
