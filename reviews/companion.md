# Independent AI review of the companion and the path

On 14 December 2026 an AI reviewer who contributed to `Rota.lean` and
`Endpoints.lean` checked the following other modules for correctness and
clarity. This is a partial review by a separate AI agent, with no claim
of human review.

## Companion calculation

I compared `Model`, `Rows`, `Recurrence`, `Stability` and `Bounds` with Section 2.
Here is the algebra connecting the manuscript to the shorter delay used in Lean.
Split the coordinates into even and odd groups, let $s$ shift the copies
within a group, and write $d=z^n$, $b=1-z$, $S=1+z+\cdots+z^{2n-1}$.
The second pairing leaves the first copy fixed before the diagonal
factor is applied. The two factors, with this diagonal absorbed, are

$$
\begin{bmatrix}S&-d\\d&b\end{bmatrix}
\begin{bmatrix}b&ds\\-ds^*&S\end{bmatrix}
=
\begin{bmatrix}
1-d^2(1-s^*)&-dS(1-s)\\
db(1-s^*)&1-d^2(1-s)
\end{bmatrix}.
$$

Thus the two equations in the comment in `Model` describe the homogeneous
recurrence, with $z$ acting as a unit delay. The degree is at most $3n-1$.
A delay of length $j+1$ uses row $j$, of weight $2^{-j}$. In particular the
smallest row index used is $n-1$. The sum of the weights for the moving
sum is bounded by $4\cdot2^{-n}$. This agrees with the error bound
$32\cdot2^{-n}$ in `Bounds`.

In `stabilize`, the first differences telescope. Substituting the second
recurrence gives $x_{k+4n+1}-x_{k+4n}=-s y_{k+3n+1}$, then
$y_{k+5n+1}=0$ by $s^*s=1$. The remaining constant coordinate lies in
$\ker s^*$. Every row at time $13n$ sees the stabilized zeroth row, as
$j<3n$. This explains the slack in choosing $16n$ for both powers.
The check $qp=1$ ensures that the stable copy is the whole input space.

## Path and wraparound

In `Interpolation`, the interior squared norm is
$L^{-2j}\|x\|^2+L^{-2(n-j)}\|Fx\|^2$. The equality $BF=FA$ bounds
the action of $A$ in both terms. At the endpoints the bounds on $F$
and $F^{-1}$ cost at most a factor of two in squared norm, giving
successive maps and inverses of norm at most $2L$.
In `Path`, the diagonal $(n+1)Z_j+jI$ gains exactly $I$ on each
interior edge. The final edge gives error $(n+1)(A-B-I)$, with the
sign required by $DX-XD$.

I found no mathematical or indexing issue in these modules. I ran
`lake build Commutators.Stability Commutators.Bounds Commutators.Path`
successfully with Lean 4.35.0. Separate `#print axioms` checks on
`Model.nil`, `Model.rec_x`, `Model.rec_y`, `Model.eigen`, `Model.retract`,
`stabilize`, `Model.stable`, `Model.left_eigen`, `Model.bounds`,
`interpolate` and `from_path` in the `Commutators` namespace each
reported only `propext`, `Classical.choice` and `Quot.sound`.
This review concerns these components, independently of the final
Comparator run.
