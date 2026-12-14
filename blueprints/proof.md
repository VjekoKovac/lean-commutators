# The logarithmic upper bound

This guide follows the proof in Lean. All declaration names are relative to `Commutators`.
The goal is the right-hand inequality of Theorem 1 of Vjekoslav Kovač,
*Commutators close to the identity*. The construction uses only the translation
by the identity from §§2–4. The extra translation by a rank-one projection in
the paper serves the prescribed-commutator problem in Theorem 2.

Throughout, $H$ is an arbitrary infinite-dimensional complex Hilbert space,
$I$ is its identity operator and $\|\cdot\|$ denotes the operator norm on
$\mathcal B(H)$. Fix an integer $n\ge 6$. At this scale [`at_scale`](../Solution.lean) constructs $D,X$
satisfying

$$
\|DX-XD-I\|\le 128(n+1)2^{-n},
\qquad \|D\|\|X\|\le (13+2L+1)^3(n+1),
\qquad L=1000\cdot 256^{96}.
$$

## 1. Building blocks on the original space

[Finite families](../Commutators/Cuntz.lean) and
[countable amplification](../Commutators/Amplify.lean) implement the direct
sums and tensor multiplicities.

* `exists_cuntzFamily_fin` partitions an infinite Hilbert basis into any positive
  finite number of equicardinal pieces. The corresponding isometries $w_j$
  satisfy $w_j^*w_k=\delta_{jk}I$ and $\sum_j w_jw_j^*=I$.
* `exists_amplification` uses $\mathbb N\times\iota\simeq\iota$ for an infinite
  basis index set $\iota$ to realize $H$ as a Hilbert sum of countably many
  copies of $H$. Write $\psi(Z)$ for the diagonal action of $Z$ on these
  copies. Even and odd reindexings give a Cuntz pair $u,v$. The unilateral
  shift $s$ and the zeroth-coordinate inclusion $i$ form another Cuntz pair.
  Thus $\psi(Z)$ commutes with $u,v,s$, and $\psi(Z)i=iZ$.

All subsequent operators act on $H$. In particular these identifications also
cover nonseparable spaces.

## 2. Companion operators by recurrence

The formal analogue of the companion calculation in §2 works with an amplified
copy of the distinguished summand. It proves stabilization of powers directly
from the two coordinate recurrences.

Use [`delay`](../Commutators/Delay.lean) on $3n$ copies, with coordinate
projections $r_j$, $0\le j<3n$. Its shift $A=J$ has weight two, so $r_0A=0$
and $r_{j+1}A=2r_j$. The diagonal action $\theta$ satisfies
$r_j\theta(Z)=Zr_j$. Set $\varphi=\theta\circ\psi$ and write

$$
R_j=2^{-j}r_j,\qquad X_j=u^*R_j,\qquad Y_j=v^*R_j.
$$

The [model](../Commutators/Model.lean) places all corrections in row zero by setting

$$
\begin{aligned}
f&=(I-s^*)X_{2n-1}+\sum_{j=0}^{2n-1}(I-s)Y_{3n-j-2},\\
h&=(I-s)Y_{2n-1}-(I-s^*)(X_{n-1}-X_n),\\
B&=A+r_0^*(uf+vh).
\end{aligned}
$$

To see the connection with the paper, put $d=z^n$, $b=1-z$ and
$S=1+z+\cdots+z^{2n-1}$. On the two components indexed by $u,v$ the
polynomial in §2 takes the form

$$
\begin{bmatrix} S & -dI \\ dI & b \end{bmatrix}
\begin{bmatrix} b & ds \\ -ds^* & S \end{bmatrix}
=
\begin{bmatrix}
I-d^2(I-s^*) & -dS(I-s)\\
db(I-s^*) & I-d^2(I-s)
\end{bmatrix}.
$$

Here scalar entries act by multiples of $I$. The second factor combines the
shifted pairing with multiplication by $b$ on coordinate zero. The formula
uses $bS=1-d^2$. Its degree is at most $3n-1$, allowing the shorter delay
length above. This polynomial identity explains the choice of coefficients.
Lean uses the displayed definitions of $f,h,B$ directly.

For $x_t=X_0B^t$ and $y_t=Y_0B^t$,
[`Model.rec_x` and `Model.rec_y`](../Commutators/Rows.lean) give, for $k\ge0$,

$$
\begin{aligned}
x_{k+3n}&=(I-s^*)x_{k+n}+\sum_{j=0}^{2n-1}(I-s)y_{k+j+1},\\
y_{k+3n}&=(I-s)y_{k+n}-(I-s^*)(x_{k+2n}-x_{k+2n-1}).
\end{aligned}
$$

Subtract the first equation at $k+n$ from the one at $k+n+1$.
The sum telescopes. Substituting the second equation at $k+1$ yields

$$
x_{k+4n+1}-x_{k+4n}=-s y_{k+3n+1}.
$$

The second equation at $k+2n+1$ now gives
$y_{k+5n+1}=(I-s+(I-s^*)s)y_{k+3n+1}=0$. Consequently $x_t$ is constant
for $t\ge6n$. The first equation then gives $s^*x_{6n}=0$, so $x_{6n}=ii^*x_{6n}$. See [`stabilize`](../Commutators/Recurrence.lean).

Define $g$ by $r_jg=2^jI$ and put $p=gui$, $q=i^*x_{16n}$. The normalized
rows of $p$ all equal $ui$. Substitution gives $Bp=p$ and $qp=I$.
For any $k\ge13n$, each row $R_j B^k=R_0 B^{k-j}$ has stabilized. Hence
$B^k=pq$, which also implies $qB=q$. The shift satisfies $A^{16n}=0$.
See [`Model.stable`](../Commutators/Stability.lean).

The geometric weights give $\|f\|\le10\cdot2^{-n}$ and $\|h\|\le8\cdot2^{-n}$.
[`Model.bounds`](../Commutators/Bounds.lean) and
[`Model.equivariance`](../Commutators/Equivariance.lean) supply the remaining
properties of [`Companion`](../Commutators/Data.lean),

$$
\begin{aligned}
&\|A\|,\|B\|\le3,\qquad \|A-B\|\le32\cdot2^{-n},\qquad
\|p\|,\|q\|\le8^{16n},\\
&[A,\varphi(Z)]=[B,\varphi(Z)]=0,\qquad
\varphi(Z)p=pZ,\qquad q\varphi(Z)=Zq .
\end{aligned}
$$

[`exists_companion`](../Commutators/Companion.lean) assembles these facts on $H$.

## 3. Comparing an operator with a translate

Put $m=16n$ and $E=pq$. By [`deflate`](../Commutators/Rota.lean), each of
$W=A$ and $W=B-E$ satisfies $W^m=0$ and $\|W^j\|\le8^m$ for all $j\ge0$.
For the second operator use $(B-E)^j=B^j-E$ for $j>0$.
The finite Gram operator in [`rota`](../Commutators/Rota.lean) is

$$
G_W=\sum_{j=0}^{m-1}((8W)^j)^*(8W)^j
=I+(8W)^*G_W(8W).
$$

Thus $G_W\ge I$ and $G_W^{1/2} W G_W^{-1/2}$ has norm at most $1/8$.
Write $S=G_A^{1/2}$, $U=G_{B-E}^{1/2}$, $P=SAS^{-1}$ and $Q=U(B-E)U^{-1}$.
Both changes of coordinates and their inverses have norm at most
$M=256^m$. They commute with $\varphi(Z)$ for every $Z$, since $W$ and $W^*$
do so and the continuous functional calculus preserves commutation.

For the identity translation in §3, a single fixed point gives the required
absorption. In a fresh two-summand decomposition,
[`fixed`](../Commutators/Fixed.lean) solves

$$
Z-I=\operatorname{diag}(P\varphi(Z),-Q\varphi(Z)).
$$

The right side is Lipschitz with constant at most $1/4$ by contractivity of
the star algebra homomorphism $\varphi$ and the two norm bounds $1/8$.
The solution satisfies $\|Z\|\le2$. Put $Y=\varphi(Z)$.

The block calculation in [`trade`](../Commutators/Trade.lean) starts with
$V=\operatorname{diag}(Z-I,-Z)$. Interchanging its outer summands conjugates
$V$ to $-V-I$. Split the first summand by the fixed point equation.
Conjugation by $\operatorname{diag}(S^{-1},U^{-1},I)$ gives
$\operatorname{diag}(AY,-(B-E)Y,-Z)$. The involution

$$
J_0=\begin{bmatrix} I&0&0\\0&I-pq&p\\0&q&0\end{bmatrix}
$$

exchanges the third copy with the distinguished part of the second.
Indeed $qp=I$, $Bp=p$, $qB=q$, $Yp=pZ$ and $qY=Zq$. Conjugation by $J_0$
gives $A_0=\operatorname{diag}(AY,-BY,0)$. Transporting the outer swap
along these conjugations makes $A_0$ similar to $-A_0-I$. Finally swap
the first two of the three blocks to obtain $B_0=\operatorname{diag}(BY,-AY,0)-I$.

The error $A_0-B_0-I$ is $\operatorname{diag}((A-B)Y,(A-B)Y,0)$.
[`Trade.endpoint_norms` and `Trade.sim_norms`](../Commutators/TradeBounds.lean) use $\|J_0\|\le5M^2$
and give $1000M^6\le L^n$ as a bound for the similarity and its inverse.
Thus [`endpoints`](../Commutators/Endpoints.lean) gives an invertible $F$ with

$$
B_0 F=FA_0,\qquad \|F\|,\|F^{-1}\|\le L^n,\qquad
\|A_0\|,\|B_0\|\le13,\qquad \|A_0-B_0-I\|\le128\cdot2^{-n}.
$$

## 4. A cyclic shift with bounded weights

[`interpolate`](../Commutators/Interpolation.lean) distributes $F$ over $n$
steps using the quadratic forms

$$
e_j(x)=L^{-2j}\|x\|^2+L^{-2(n-j)}\|Fx\|^2,\qquad 0\le j\le n.
$$

Take $T_0=I$, $T_n=F$, and choose $T_j$ in the interior by taking the positive square root of
$L^{-2j}I+L^{-2(n-j)}F^*F$, so that $\|T_jx\|^2=e_j(x)$. At both endpoints one still has
$\|T_jx\|^2\le e_j(x)\le 2\|T_jx\|^2$. Consecutive forms differ by a factor
at most $L^2$ in either direction. Hence $U_j=T_{j+1}T_j^{-1}$ and its inverse
have norm at most $2L$ for $j<n$. Since $B_0 F=FA_0$, the bound
$e_j(A_0x)\le 13^2 e_j(x)$ shows that $Z_j=T_jA_0T_j^{-1}$ has norm at
most $13$ throughout the interior. This holds at both endpoints by construction.

Use $n+1$ copies with cyclic indexing and put $U_n=I$.
The [cyclic shift](../Commutators/Cyclic.lean) sends copy $j$ to $j+1$ by
$X_{j+1,j}=U_j$. Define the reverse shift by
$D_{j,j+1}=((n+1)Z_j+jI)U_j^{-1}$.
The commutator on copy $j+1$ equals $I$ for $j<n$ because
$Z_{j+1}=U_j Z_j U_j^{-1}$. On copy zero the error equals
$(n+1)(A_0-B_0-I)$. Orthogonality bounds each weighted shift by the largest
norm of its blocks. [`from_path`](../Commutators/Path.lean) gives the two
estimates at the start of this guide.

## 5. Choosing the scale

For $0<\varepsilon\le1/2$, the proof combines [`explicit_choice`](../Commutators/Scale.lean)
with the fixed-scale estimate, taking

$$
n=20+\left\lceil \frac{\log(1/\varepsilon)}{\log(4/3)}\right\rceil,\qquad
C=(13+2L+1)^3\left(\frac1{\log(4/3)}+\frac{22}{\log 2}\right).
$$

Bernoulli's inequality gives $n+1\le 2(3/2)^n$. The rational estimate
$256(3/4)^{20}\le1$ then yields

$$
128(n+1)2^{-n}\le256(3/4)^n\le(3/4)^{n-20}\le\varepsilon.
$$

For the cost bound, the ceiling increases its argument by at most one.
Since $\log(1/\varepsilon)\ge\log 2$, we have

$$
n+1\le22+\frac{\log(1/\varepsilon)}{\log(4/3)}
\le\left(\frac1{\log(4/3)}+\frac{22}{\log 2}\right)\log(1/\varepsilon).
$$

The definition [`upperConstant`](../Solution.lean) gives this same $C$ in
every universe. The theorem `witnesses` uses it explicitly, and
[`witness_bound`](../Solution.lean) quantifies it existentially.
Taking $A=DX-XD$ in the outer infimum and the specific $D,X$ in the inner one gives
[`upper_bound`](../Solution.lean) by [`m_le`](../Commutators/Cost.lean).
The choice of $C$ is independent of the Hilbert space and of $\varepsilon$.
