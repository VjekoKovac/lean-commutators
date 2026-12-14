# Independent AI review of the translation and the upper estimate

I am an AI reviewer. I wrote the separate finite shift and companion
norm estimates in `Cyclic`, `Delay` and `Bounds`. I reviewed the following
modules, written by other AI agents.

## Translation by the identity

I checked `Fixed`, `TradeDefs`, `Trade` and `TradeBounds` against the role
of the comparison in Section 3 of Kovač's manuscript. For Theorem 1 only
the translation by the identity is needed. The fixed point replaces the
countable list of pairs. These files make no assertion about simultaneously
translating by a rank-one projection.

With the notation of `Trade.lean`, set $E=pq$, $P=SAT$, $Q=U(B-E)V$
and $Y=\varphi(Z)$. The fixed point equation reads

$$
Z-I=\operatorname{diag}(PY,-QY).
$$

The amplification is contractive. Each of the two terms in the difference
of the fixed point map has norm at most $1/8$ times the input difference,
so the Lipschitz bound is $1/4$. The norm of the fixed point is at most
$4/3$, which suffices for the stated bound of $2$.

I checked the order and signs in the comparison by following the three
coordinates with inclusions $u^2,uv,v$.

1. The outer swap takes $M=\operatorname{diag}(Z-I,-Z)$ to $-M-I$.
   Conjugation by $\operatorname{diag}(T,V,I)$ undoes the two similarities.
   Moving $Y$ past $T,V$ is justified by the two commutation hypotheses.
2. On the last two coordinates the exchange sends $(x,z)$ to
   $((I-E)x+pz,qx)$. Its square is the identity by $qp=I$. In particular,
   the argument allows a nonorthogonal idempotent $E$. The equations
   $Bp=p$, $qB=q$, $Yp=pZ$ and $qY=Zq$ imply
   $(I-E)(B-E)Y=BY(I-E)$, $q(B-E)Y=0$ and $BYp=pZ$.
   The resulting operator is $A_0=\operatorname{diag}(AY,-BY,0)$.
3. The transported outer swap $k$ therefore satisfies
   $kA_0=(-A_0-I)k$. Swapping the first two blocks with $y$ gives
   $B_0=\operatorname{diag}(BY,-AY,0)-I$ and $B_0(yk)=(yk)A_0$.
   The inverse of $yk$ is $ky$. In particular, the error is $A_0-B_0-I$,
   with two equal blocks $(A-B)Y$.

The triangle inequality gives the endpoint norm bound $13$ and error
bound $4d$ when $\|A-B\|\le d$. For $L\ge1$ bounding the six input maps
$p,q,S,T,U,V$, the exchange costs at most $2+L^2+2L\le5L^2$.
The two similarity norms are at most
$2(5L^2)^2(3L)^2=450L^6\le1000L^6$. These estimates have no dependence
on the Hilbert space dimension.

## Cost and scale

I checked `Cost.lean` and `Scale.lean` against Sections 1 and 4. The
infima are over the exact equation and the closed error ball respectively.
The use of extended nonnegative reals handles an empty feasible set.
The witness lemma gives upper bounds without assuming either infimum is
attained.

For $0<\varepsilon\le1/2$, put $\ell=\log(1/\varepsilon)\ge\log 2$ and
$c=\log(4/3)>0$. The proof in `explicit_choice` takes
$m=\lceil\ell/c\rceil$ and $n=m+20$. In particular $n\ge6$ and
$(3/4)^m\le\varepsilon$. Bernoulli's inequality yields
$n+1\le2(3/2)^n$. The exact rational inequality
$256(3/4)^{20}=3486784401/4294967296<1$ justifies the extra twenty steps.
Hence

$$
128(n+1)2^{-n}\le 256(3/4)^{20}(3/4)^m\le\varepsilon.
$$

The upper estimate on the ceiling gives
$n+1\le\ell/c+22\le(1/c+22/\log 2)\ell$.
The bound is uniform in the Hilbert space and valid at $\varepsilon=1/2$.

## Findings and checks

I found no mathematical gap in these steps. One detail worth flagging
for readers is that the local argument named `Z` in `Trade.endpoint_norms`
denotes the amplified operator $Y$ above. The final application passes
`φ Z` and uses contractivity to transfer the bound.

I ran `lake build Commutators.Trade Commutators.Cost Commutators.Scale`
successfully with Lean 4.35.0. In a separate Lean file importing those modules, I ran
`#print axioms` on each declaration below. Each reported exactly
`[propext, Classical.choice, Quot.sound]`.

- `Commutators.Trade.endpoint_norms`
- `Commutators.Trade.sim_norms`
- `Commutators.fixed`
- `Commutators.m_le`
- `Commutators.explicit_choice`
- `Commutators.trade`

This AI review concerns only the listed modules. The main theorem and
Comparator run require separate verification.
