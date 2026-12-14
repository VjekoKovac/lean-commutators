module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# The self-similar operator

For the translation by the identity alone, the two lists in §3 can be replaced
by one operator and its negative. A contraction gives the required operator.
-/

@[expose] public section

namespace Commutators

/-- Solve the equation used to absorb one additional summand on either side.
The amplification `φ` is norm contractive, so these two terms together have
Lipschitz constant at most `1/4`. -/
theorem fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u v P Q : H →L[ℂ] H) (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hp : ‖P‖ ≤ 1 / 8) (hq : ‖Q‖ ≤ 1 / 8) :
    ∃ Z : H →L[ℂ] H, ‖Z‖ ≤ 2 ∧
      Z - 1 = u * (P * φ Z) * star u - v * (Q * φ Z) * star v := by
  let L := fun Z : H →L[ℂ] H ↦ u * (P * φ Z) * star u - v * (Q * φ Z) * star v
  have term (a b Z : H →L[ℂ] H) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1 / 8) :
      ‖a * (b * φ Z) * star a‖ ≤ (1 / 8) * ‖Z‖ := by
    have hφ := NonUnitalStarAlgHom.norm_apply_le φ Z
    calc
      _ ≤ ‖a * (b * φ Z)‖ * ‖star a‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * (‖b‖ * ‖φ Z‖) * ‖a‖ := by
        rw [norm_star]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 / 8 * ‖Z‖) * 1 := by gcongr
      _ = _ := by rw [one_mul, mul_one]
  have bound (Z : H →L[ℂ] H) : ‖L Z‖ ≤ (1 / 4) * ‖Z‖ := by
    unfold L
    exact (norm_sub_le _ _).trans ((add_le_add (term u P Z hu hp)
      (term v Q Z hv hq)).trans (by linarith))
  let F := fun Z : H →L[ℂ] H ↦ L Z + 1
  have hc : ContractingWith (1 / 4) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Z W ↦ ?_⟩
    have hdiff : F Z - F W = L (Z - W) := by
      simp only [F, L, map_sub, mul_sub, sub_mul]
      abel
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    simpa using bound (Z - W)
  let Z := hc.fixedPoint F
  have heq : L Z + 1 = Z := hc.fixedPoint_isFixedPt
  refine ⟨Z, ?_, sub_eq_iff_eq_add.mpr heq.symm⟩
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hZ : ‖Z‖ ≤ 1 / 4 * ‖Z‖ + 1 := calc
    ‖Z‖ = ‖L Z + 1‖ := congrArg norm heq.symm
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (bound Z) h1)
  linarith

end Commutators
