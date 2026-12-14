module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Cost and the upper estimate from witnesses

The two infima in §1 are taken in the complete lattice of extended nonnegative
reals. A single admissible pair gives an upper bound without assuming that
either infimum is attained.
-/

@[expose] public section

namespace Commutators

open scoped ENNReal
universe u

/-- The infimum of the products of the operator norms over exact representations
of `A` as a commutator. It is infinite when no such representation exists. -/
noncomputable def cost {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ D : H →L[ℂ] H, ⨅ X : H →L[ℂ] H, ⨅ _ : D * X - X * D = A, ENNReal.ofReal (‖D‖ * ‖X‖)

/-- The quantity `m_H(ε)` from the paper, with the closed tolerance constraint. -/
noncomputable def m (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ A : H →L[ℂ] H, ⨅ _ : ‖A - 1‖ ≤ ε, cost A

/-- One admissible pair suffices for the upper estimate on the two infima. -/
theorem m_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε B : ℝ} (D X : H →L[ℂ] H) (h : ‖D * X - X * D - 1‖ ≤ ε)
    (hB : ‖D‖ * ‖X‖ ≤ B) : m H ε ≤ ENNReal.ofReal B := by
  unfold m
  refine iInf_le_of_le (D * X - X * D) (iInf_le_of_le h ?_)
  unfold cost
  exact iInf_le_of_le D (iInf_le_of_le X (iInf_le_of_le rfl (ENNReal.ofReal_le_ofReal hB)))

end Commutators
