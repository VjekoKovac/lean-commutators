module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Commutators close to the identity, Theorem 1 (upper bound)

Independent specification for Lean Comparator. The only holes are the two
reference statements here. Neither this module nor its declarations are imported
by the solution. Both conclusions use the natural logarithm.
-/

@[expose] public section

namespace Commutators
open scoped ENNReal
universe u

/-- Cost of an exact commutator. The empty infimum is infinity. -/
noncomputable def cost {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ D : H →L[ℂ] H, ⨅ X : H →L[ℂ] H, ⨅ _ : D * X - X * D = A, ENNReal.ofReal (‖D‖ * ‖X‖)

/-- Infimum of the cost over the closed operator-norm ball at the identity. -/
noncomputable def m (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ A : H →L[ℂ] H, ⨅ _ : ‖A - 1‖ ≤ ε, cost A

/-- The witness form proved in Section 4, with one absolute constant. -/
theorem witness_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          ∃ D X : H →L[ℂ] H, ‖D * X - X * D - 1‖ ≤ ε ∧
            ‖D‖ * ‖X‖ ≤ C * Real.log (1 / ε) := by
  sorry

/-- The right-hand inequality of Theorem 1. -/
theorem upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          m H ε ≤ ENNReal.ofReal (C * Real.log (1 / ε)) := by
  sorry

end Commutators
