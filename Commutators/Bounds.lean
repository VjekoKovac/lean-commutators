module

public import Commutators.Model
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norms of the companion operators

The nonzero feedback terms occur only after a delay of at least `n`.
We sum the geometric weights before bounding the norm of the feedback.
-/

@[expose] public section

namespace Commutators.Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ}

private theorem half_sum (n : ℕ) (hn : 6 ≤ n) :
    (∑ j ∈ Finset.range (2*n), (1/2 : ℝ)^(3*n-j-2)) ≤ 4 * (1/2 : ℝ)^n := by
  have h : (∑ j ∈ Finset.range (2*n), (1/2 : ℝ)^j) ≤ 2 := by
    have e := geom_sum_mul (1/2 : ℝ) (2*n)
    linarith [show 0 ≤ (1/2 : ℝ)^(2*n) by positivity]
  rw [← Finset.sum_range_reflect]
  calc
    _ = (1/2 : ℝ)^(n-1) * (∑ j ∈ Finset.range (2*n), (1/2 : ℝ)^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← pow_add]
      have := Finset.mem_range.mp hj
      congr 1
      omega
    _ ≤ (1/2 : ℝ)^(n-1) * 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4 * (1/2 : ℝ)^n := by
      conv_rhs => rw [show n = n-1+1 by omega, pow_succ]
      ring

private theorem iso_le {T : H →L[ℂ] H} (h : star T * T = 1) : ‖T‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, h, one_pow]
  exact ContinuousLinearMap.norm_id_le

private theorem left_le {T : H →L[ℂ] H} (h : ‖T‖ ≤ 1) (A : H →L[ℂ] H) :
    ‖T * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

private theorem prod_le {T A : H →L[ℂ] H} {c d : ℝ} (h : ‖T‖ ≤ c) (k : ‖A‖ ≤ d) :
    ‖T * A‖ ≤ c * d :=
  (norm_mul_le _ _).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

omit [CompleteSpace H] in
private theorem diff_le {T : H →L[ℂ] H} (h : ‖T‖ ≤ 1) : ‖1 - T‖ ≤ 2 := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (norm_sub_le _ _).trans ((add_le_add h1 h).trans (by norm_num))

variable (a : Model H n)

private theorem row_le (j : ℕ) (hj : j < 3*n) : ‖a.row j‖ ≤ (1/2 : ℝ)^j := by
  rw [row, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (a.hr j hj)

private theorem X_le (j : ℕ) (hj : j < 3*n) : ‖a.X j‖ ≤ (1/2 : ℝ)^j :=
  (left_le (T := star a.u) (by rw [norm_star]; exact iso_le a.huv.star_mul_u) _).trans
    (a.row_le j hj)

private theorem Y_le (j : ℕ) (hj : j < 3*n) : ‖a.Y j‖ ≤ (1/2 : ℝ)^j :=
  (left_le (T := star a.v) (by rw [norm_star]; exact iso_le a.huv.star_mul_v) _).trans
    (a.row_le j hj)

private theorem feedback_le : ‖a.f‖ + ‖a.h‖ ≤ 32 * (1/2 : ℝ)^n := by
  have hn := a.hn
  have hs := iso_le a.hsi.star_mul_u
  have hs' : ‖star a.s‖ ≤ 1 := by rw [norm_star]; exact hs
  have he : (1/2 : ℝ)^(2*n-1) ≤ (1/2 : ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he' : (1/2 : ℝ)^(n-1) = 2 * (1/2 : ℝ)^n := by
    conv_rhs => rw [show n = n-1+1 by omega, pow_succ]
    ring
  have hsum : ‖∑ j ∈ Finset.range (2*n), (1-a.s) * a.Y (3*n-j-2)‖ ≤
      2 * (4 * (1/2 : ℝ)^n) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (half_sum n hn) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => prod_le (diff_le hs) (a.Y_le _ (by omega)))
  have hf : ‖a.f‖ ≤ 10 * (1/2 : ℝ)^n := by
    unfold f
    apply (norm_add_le _ _).trans
    apply (add_le_add (prod_le (diff_le hs') ((a.X_le (2*n-1) (by omega)).trans he))
      hsum).trans
    linarith
  have hh : ‖a.h‖ ≤ 8 * (1/2 : ℝ)^n := by
    unfold h
    apply (norm_sub_le _ _).trans
    have hX := (norm_sub_le _ _).trans
      (add_le_add (a.X_le (n-1) (by omega)) (a.X_le n (by omega)))
    apply (add_le_add (prod_le (diff_le hs) ((a.Y_le (2*n-1) (by omega)).trans he))
      (prod_le (diff_le hs') hX)).trans
    linarith
  linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]

/-- Geometric closeness, bounded norm and exponential bounds for the
inclusion and retraction of the stationary subspace. -/
theorem bounds : ‖a.J - a.B‖ ≤ 32 * (1 / 2 : ℝ)^n ∧ ‖a.B‖ ≤ 3 ∧
    ‖a.p‖ ≤ (8 : ℝ)^(16*n) ∧ ‖a.q‖ ≤ (8 : ℝ)^(16*n) := by
  have hn := a.hn
  have hu := iso_le a.huv.star_mul_u
  have hv := iso_le a.huv.star_mul_v
  have hi := iso_le a.hsi.star_mul_v
  have hd : ‖a.J - a.B‖ ≤ 32 * (1/2 : ℝ)^n := by
    rw [B, sub_add_cancel_left, norm_neg]
    have hr : ‖star (a.r 0)‖ ≤ 1 := by rw [norm_star]; exact a.hr _ (by omega)
    exact (left_le hr _).trans ((norm_add_le _ _).trans
      ((add_le_add (left_le hu _) (left_le hv _)).trans a.feedback_le))
  have hb : ‖a.B‖ ≤ 3 := by
    have he : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hd' := norm_sub_le a.J (a.J-a.B)
    rw [sub_sub_cancel] at hd'
    linarith [a.hJ]
  refine ⟨hd, hb, ?_, ?_⟩
  · have hprod := (left_le hu _).trans hi
    have h := (norm_mul_le a.g (a.u * a.i)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)
    exact (h.trans a.hgn).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 8)
      (3*n)).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · have hi' : ‖star a.i‖ ≤ 1 := by rw [norm_star]; exact hi
    have hx : ‖a.X 0‖ ≤ 1 := by simpa using a.X_le 0 (by omega)
    exact (left_le hi' _).trans ((left_le hx _).trans
      ((norm_pow_le' a.B (show 0 < 16*n by omega)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (by norm_num)) _)))

end Commutators.Model
