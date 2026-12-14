module

public import Commutators.Data

/-!
# Coordinates for the companion pair

The rows of the weighted shift are numbered from the feedback row. Writing
`d = z^n`, `b = 1-z` and `S = ∑_{j<2n} z^j`, multiplication of the two
pairings in Section 2 gives the equations

* x = d²(1-s*) x + d S (1-s) y,
* y = d²(1-s) y - d b (1-s*) x.

Here s shifts the copies in the first component, and i inserts the first
copy. We implement these identities as recurrences. The factor 2 on each
shift edge is compensated by 2⁻ʲ in row j. The largest row index is 3n-2, so the largest time delay is 3n-1.
-/

@[expose] public section
noncomputable section

namespace Commutators

structure Model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) where
  hn : 6 ≤ n
  u : H →L[ℂ] H
  v : H →L[ℂ] H
  s : H →L[ℂ] H
  i : H →L[ℂ] H
  ψ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)
  huv : IsCuntzPair u v
  hsi : IsCuntzPair s i
  hψ : ∀ X, Commute u (ψ X) ∧ Commute v (ψ X) ∧ Commute s (ψ X) ∧ ψ X * i = i * X
  r : ℕ → H →L[ℂ] H
  J : H →L[ℂ] H
  θ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)
  g : H →L[ℂ] H
  hJ : ‖J‖ ≤ 2
  hr : ∀ j < 3*n, ‖r j‖ ≤ 1
  hzero : r 0 * J = 0
  hstep : ∀ j, j+1 < 3*n → r (j+1) * J = (2:ℝ) • r j
  hrow : ∀ j < 3*n, r j * star (r 0) = if j = 0 then 1 else 0
  hext : ∀ X Y, (∀ j < 3*n, r j * X = r j * Y) → X = Y
  hθ : ∀ X j, j < 3*n → r j * θ X = X * r j
  hcomm : ∀ X, Commute J (θ X)
  hg : ∀ j < 3*n, r j * g = (2:ℝ)^j • (1 : H →L[ℂ] H)
  hgn : ‖g‖ ≤ (2:ℝ)^(3*n)

namespace Model
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} (a : Model H n)

def φ := a.θ.comp a.ψ

def row (j : ℕ) := (1/2 : ℝ)^j • a.r j

def X (j : ℕ) := star a.u * a.row j

def Y (j : ℕ) := star a.v * a.row j

def f := (1-star a.s) * a.X (2*n-1) +
  ∑ j ∈ Finset.range (2*n), (1-a.s) * a.Y (3*n-j-2)

def h := (1-a.s) * a.Y (2*n-1) - (1-star a.s) * (a.X (n-1) - a.X n)

def B := a.J + star (a.r 0) * (a.u * a.f + a.v * a.h)

def p := a.g * (a.u * a.i)

def q := star a.i * (a.X 0 * a.B^(16*n))

end Model
end Commutators
