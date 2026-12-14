module

public import Commutators

/-!
# Commutators close to the identity

The upper bound in Theorem 1 of Vjekoslav Kovač's manuscript.
We first construct witnesses at every integer scale, then choose the scale
uniformly in the Hilbert space, and finally take the two infima.
-/

@[expose] public section

namespace Commutators
open scoped ENNReal
universe u

/-- All operator estimates at a fixed scale. -/
theorem at_scale {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ Module.Finite ℂ H) (n : ℕ) (hn : 6 ≤ n) :
    ∃ D X : H →L[ℂ] H, ‖D * X - X * D - 1‖ ≤ (n + 1 : ℝ) * (128 * (1/2 : ℝ)^n) ∧
      ‖D‖ * ‖X‖ ≤ (13 + 2 * scale + 1)^3 * (n + 1 : ℝ) := by
  obtain ⟨c⟩ := exists_companion hH n hn
  obtain ⟨A, B, F, G, hFG, hGF, he, hw, hA, hB, hF, hG⟩ :=
    endpoints hH n (by omega) c
  exact from_path hH n (by omega) 13 scale (by norm_num) scale_ge
    A B F G hA hB hF hG hFG hGF he _ (by positivity) hw

/-- An explicit absolute constant. Its size has not been optimized. -/
noncomputable def upperConstant : ℝ :=
  (13 + 2 * scale + 1)^3 * (1 / Real.log (4 / 3) + 22 / Real.log 2)

theorem upperConstant_pos : 0 < upperConstant := by
  have hs : 0 < scale := lt_of_lt_of_le zero_lt_one scale_ge
  have hc : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold upperConstant
  positivity

/-- The same explicit real number works in every universe. -/
theorem witnesses {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ Module.Finite ℂ H) (ε : ℝ) (hp : 0 < ε) (hh : ε ≤ 1 / 2) :
    ∃ D X : H →L[ℂ] H, ‖D * X - X * D - 1‖ ≤ ε ∧
      ‖D‖ * ‖X‖ ≤ upperConstant * Real.log (1 / ε) := by
  obtain ⟨n, hn, herr, hcost⟩ := explicit_choice ε hp hh
  obtain ⟨D, X, hDX, hprod⟩ := at_scale hH n hn
  refine ⟨D, X, hDX.trans herr, hprod.trans ?_⟩
  have hs : 0 < scale := lt_of_lt_of_le zero_lt_one scale_ge
  rw [upperConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

/-- The witness form proved in Section 4, with one absolute constant. -/
theorem witness_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          ∃ D X : H →L[ℂ] H, ‖D * X - X * D - 1‖ ≤ ε ∧
            ‖D‖ * ‖X‖ ≤ C * Real.log (1 / ε) := by
  exact ⟨upperConstant, upperConstant_pos, fun _ _ _ _ hH ↦ witnesses hH⟩

/-- The right-hand inequality of Theorem 1. -/
theorem upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          m H ε ≤ ENNReal.ofReal (C * Real.log (1 / ε)) := by
  obtain ⟨C, hC, hw⟩ := witness_bound.{u}
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ hH ε hp hh
  obtain ⟨D, X, he, hb⟩ := hw H hH ε hp hh
  exact m_le D X he hb

end Commutators
