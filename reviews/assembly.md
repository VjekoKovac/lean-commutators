# AI review of the final assembly

I reviewed `Equivariance.lean`, `Companion.lean`, `Endpoints.lean`,
`Scale.lean` and `Solution.lean` on 14 December 2026. Other AI contributors
wrote these files. I contributed to `Cost`, `Fixed` and `Trade` and supplied
an earlier version of the ceiling argument used in `Scale`. This is an AI
review of how the estimates fit together. The reviews of the individual
constructions and the separate statement review have their own scope.

## From the companion to the endpoints

I checked the direction of each intertwining relation. The row maps carry
the double amplification $\varphi=\theta\circ\psi$ to $\psi$, and the
geometric column $g$ carries $\psi$ back to $\varphi$. Because the
representations preserve adjoints, taking adjoints reverses the direction
after replacing the input operator by its adjoint. Hence $p$ carries the
original action to $\varphi$, and $q$ goes the opposite way. The relations
$qp=I$ and $B^{16n}=pq$ preserve one complete copy of the input space.

For every $n\ge6$, `exists_companion` constructs all the data on the input
Hilbert space. In particular these data do not become hypotheses of the
final theorem. Deflating $B$ gives the nilpotent $B-pq$. Commutation with
the amplification passes to the deflated operator because $pq=B^{16n}$.
It passes to its adjoint because $\varphi$ preserves adjoints. This is the
extra hypothesis needed in the Rota step.

The six norm bounds used in the comparison are all at most $256^{16n}$.
The error therefore has the stated bound $4\cdot32\cdot2^{-n}$, and
the two similarity norms satisfy

$$
1000(256^{16n})^6 \le (1000\cdot256^{96})^n.
$$

Writing $s=1000\cdot256^{96}$, the path lemma now gives error at most
$128(n+1)2^{-n}$ and norm product at most $(13+2s+1)^3(n+1)$.
Only the factor $n+1$ grows in the cost estimate.

## Constant and quantifier order

I checked the scale in `explicit_choice` against the error and cost returned
by `at_scale`. The arithmetic is also detailed in [the translation
review](translation.md). In particular $256(3/4)^{20}<1$ absorbs the
fixed prefactor in the error. The bound on $n+1$ includes the rounding,
the twenty extra steps and the closing edge. The resulting constant is

$$
(13+2s+1)^3\left(\frac{1}{\log(4/3)}+\frac{22}{\log 2}\right).
$$

It is a positive real number independent of the universe, space and
tolerance. The upper endpoint $\varepsilon=1/2$ is included. The same
pair of operators supplies the upper estimate for the infima.

## Checks and finding

I found no missing hypothesis or mismatch in these steps. The explicit
constant makes the uniformity of the proof clear. With Lean 4.35.0 I ran
`lake build Commutators.Companion Commutators.Endpoints` and
`lake build Solution` successfully. In a separate Lean file importing
`Solution`, I ran `#print axioms` on each declaration below.
Every result was `[propext, Classical.choice, Quot.sound]`.

- `Commutators.Model.equivariance`
- `Commutators.exists_companion`
- `Commutators.endpoints`
- `Commutators.explicit_choice`
- `Commutators.at_scale`
- `Commutators.upperConstant_pos`
- `Commutators.witnesses`
- `Commutators.witness_bound`
- `Commutators.upper_bound`

The independent Comparator check is recorded separately.
