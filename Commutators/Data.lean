module

public import Commutators.Cuntz
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

namespace Commutators

/-- An amplified version of the companion pair from Section 2.
The stable subspace is the range of `p`, a copy of the input space,
and `q` is the coordinate map on it. -/
structure Companion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) where
  A : H →L[ℂ] H
  B : H →L[ℂ] H
  p : H →L[ℂ] H
  q : H →L[ℂ] H
  φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)
  hA : ‖A‖ ≤ 3
  hB : ‖B‖ ≤ 3
  hd : ‖A - B‖ ≤ 32 * (1 / 2 : ℝ)^n
  hnil : A^(16*n) = 0
  hid : B^(16*n) = p * q
  hqp : q * p = 1
  hBp : B * p = p
  hqB : q * B = q
  hp : ‖p‖ ≤ (8 : ℝ)^(16*n)
  hq : ‖q‖ ≤ (8 : ℝ)^(16*n)
  hint : ∀ X, φ X * p = p * X ∧ q * φ X = X * q
  hcomm : ∀ X, Commute A (φ X) ∧ Commute B (φ X)

end Commutators
