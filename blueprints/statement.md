# Theorem 1 and the formal specification

The reference is Vjekoslav Kovač, *Commutators close to the identity*,
14 December 2026. Line numbers refer to the supplied `commutators.tex`,
whose SHA-256 is `dd3b01b07b81bcec9795850a8a6147606fb9377588ed390dd47af11aa16a4744`.

## Quantifiers and definitions

Let $H$ be any infinite-dimensional complex Hilbert space. For bounded
complex-linear endomorphisms of $H$, define

$$
[D,X]=DX-XD,\qquad
\mathfrak c(A)=\inf_{D,X\in\mathcal B(H),\ [D,X]=A}\|D\|\,\|X\|,
\qquad
m_H(\varepsilon)=\inf_{A\in\mathcal B(H),\ \|A-I\|\le\varepsilon}\mathfrak c(A).
$$

All norms here are operator norms. Both infima take values in $[0,+\infty]$
with $\inf\varnothing=+\infty$. The paper's upper bound asserts

$$
\exists C\in\mathbb R,\ C>0,\quad
\forall H\ \text{as above},\quad
\forall\varepsilon\in(0,1/2],\quad
m_H(\varepsilon)\le C\log(1/\varepsilon).
$$

The proof constructs witnesses for the same $C$. For every such $H$ and
$\varepsilon$ there exist $D,X\in\mathcal B(H)$ such that

$$
\|[D,X]-I\|\le\varepsilon,\qquad
\|D\|\,\|X\|\le C\log(1/\varepsilon).
$$

The operators may depend on $H$ and $\varepsilon$. Neither infimum has
to be attained. The witness assertion implies the infimum bound by using
$A=[D,X]$ and then taking the two infima. No converse is used.

| Source item | Formal choice in [Challenge.lean](../Challenge.lean) | Fidelity check |
| --- | --- | --- |
| Space, lines 37–39 | `H : Type u`, `NormedAddCommGroup H`, `InnerProductSpace ℂ H`, `CompleteSpace H` | Arbitrary universe, complex scalars, Hilbert completeness |
| Dimension | `¬ Module.Finite ℂ H` | Excludes exactly finite-dimensional spaces. No countability hypothesis |
| $\mathcal B(H)$ | `H →L[ℂ] H` | Continuous complex-linear endomorphisms with their operator norm |
| Product and identity | `D * X - X * D`, `1` | $D(Xx)-X(Dx)$ and $x\mapsto x$ |
| Exact cost, lines 39–44 | `cost` | Nested infima over $D,X$ and the equality, in `ℝ≥0∞` |
| Approximation cost, lines 39–44 | `m H ε` | Infimum over $A$ and the closed inequality $\|A-I\|\le\varepsilon$ |
| Tolerance, lines 46–52 | `ε : ℝ`, `0 < ε`, `ε ≤ 1 / 2` | The endpoint $1/2$ is included and zero is excluded |
| Logarithm | `Real.log (1 / ε)` | Natural logarithm. Its argument is at least two |
| Absolute constant | `∃ C : ℝ, 0 < C ∧ ∀ (H : Type u) …` | One constant before all spaces and tolerances |
| Theorem 1, right inequality | `Commutators.upper_bound` | The extended-real comparison uses `ENNReal.ofReal` on a positive quantity |
| Construction, lines 472–478 | `Commutators.witness_bound` | The bounds hold simultaneously for the same pair |

The [implementation](../Commutators/Cost.lean) gives independent definitions
with these meanings. For an empty constraint type the innermost infimum
is top in the complete lattice of extended nonnegative reals. The product
of norms and the real bound are nonnegative, so conversion by
`ENNReal.ofReal` loses no information.

## Correspondence of proof steps

| Manuscript | Lean result | Precise claim used for Theorem 1 |
| --- | --- | --- |
| §2, lines 199–307 | `exists_companion` | At every integer $n\ge6$ the [companion data](../Commutators/Data.lean) exist on $H$ with a distinguished copy of $H$ |
| §2, nilpotent similarity | `deflate`, `rota` | Remove the eventual idempotent and shrink both nilpotents to norm at most $1/8$ |
| §3, lines 308–399 | `fixed`, `trade`, `endpoints` | Similar endpoints $A_0,B_0$ of norm at most 13 satisfy $\|A_0-B_0-I\|\le128\cdot2^{-n}$ |
| §4, lines 400–471 | `interpolate`, `cyclic`, `from_path` | A path of $n$ edges and one closing edge produces the bounds below |
| §4, lines 472–478 | `at_scale`, `explicit_choice`, `witnesses`, `m_le` | Choose $n$ uniformly in $H$, obtain the witnesses, and pass to the infima |

The [proof guide](proof.md) lists the intermediate assumptions and constants.
All operator data supplied to conditional lemmas are constructed in the
proof. In particular no existence hypothesis for isometries, companion
operators, similarity maps or fixed points appears in the two final results.

## Constants and scope

With $L=1000\cdot256^{96}$ the estimates at every integer $n\ge6$ are

$$
\|[D,X]-I\|\le128(n+1)2^{-n},\qquad
\|D\|\,\|X\|\le (14+2L)^3(n+1).
$$

Lean chooses $n=20+\lceil\log(1/\varepsilon)/\log(4/3)\rceil$. One
explicit positive constant, independent even of the universe parameter, is

$$
C=(14+2L)^3\left(\frac1{\log(4/3)}+\frac{22}{\log 2}\right).
$$

The growth rate is the point of this choice. No optimal numerical value of
$C$ is claimed. The lower estimate in Theorem 1, the simultaneous rank-one
translation and the prescribed-commutator statements starting with Theorem 2
are outside this formalization.
