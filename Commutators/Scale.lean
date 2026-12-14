module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Commutators

/-- An explicit choice of approximation scale. Bernoulli's inequality absorbs
the linear factor, and twenty extra shifts absorb the constant 256. -/
theorem explicit_choice (ε : ℝ) (hp : 0 < ε) (hh : ε ≤ 1 / 2) :
    ∃ n : ℕ, 6 ≤ n ∧ (n + 1 : ℝ) * (128 * (1 / 2 : ℝ)^n) ≤ ε ∧
      (n + 1 : ℝ) ≤ (1 / Real.log (4 / 3) + 22 / Real.log 2) * Real.log (1 / ε) := by
  let L := Real.log (1 / ε)
  let c := Real.log (4 / 3)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hp).2 (by linarith))
  let m := ⌈L / c⌉₊
  let n := m + 20
  refine ⟨n, by unfold n; omega, ?_, ?_⟩
  · have hlinear : (n : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ)^n := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
      linarith
    have hexp : (3 / 4 : ℝ)^m ≤ ε := by
      have hprod := (div_le_iff₀ hc).mp (show L / c ≤ (m : ℝ) from Nat.le_ceil _)
      dsimp [L] at hprod
      rw [one_div, Real.log_inv] at hprod
      have he := (Real.le_log_iff_exp_le hp).mp (show (m : ℝ) * -c ≤ Real.log ε by linarith)
      rw [Real.exp_nat_mul, Real.exp_neg, show c = Real.log (4 / 3) from rfl,
        Real.exp_log (by norm_num)] at he
      norm_num at he
      exact he
    calc
      _ = 128 * ((n : ℝ) + 1) * (1 / 2 : ℝ)^n := by ring
      _ ≤ 128 * (2 * (3 / 2 : ℝ)^n) * (1 / 2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlinear (by norm_num)) (by positivity)
      _ = 256 * (3 / 4 : ℝ)^n := by
        rw [mul_assoc, mul_assoc, ← mul_pow, show (3 : ℝ) / 2 * (1 / 2) = 3 / 4 by norm_num]
        ring
      _ = (256 * (3 / 4 : ℝ)^20) * (3 / 4 : ℝ)^m := by
        rw [show n = 20 + m by omega, pow_add, mul_assoc]
      _ ≤ 1 * (3 / 4 : ℝ)^m := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ ε := by simpa using hexp
  · have hceil : (m : ℝ) ≤ L / c + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (h₂.le.trans hlo) hc.le)).le
    have h₀ : 22 ≤ 22 / Real.log 2 * L := by
      calc
        _ = 22 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ h₂.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    change ((m + 20 : ℕ) : ℝ) + 1 ≤ (1 / c + 22 / Real.log 2) * L
    rw [Nat.cast_add, add_mul, div_mul_eq_mul_div₀, one_mul]
    norm_num
    linarith

end Commutators
