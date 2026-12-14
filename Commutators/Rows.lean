module

public import Commutators.Model

/-!
# The companion calculation in time coordinates

The rescaled rows shift by exactly one place. The two components of the
zeroth row therefore satisfy the polynomial equations from Section 2, read
as finite recurrences. The constant history in the defect coordinate is a
right eigenvector with eigenvalue one.
-/

@[expose] public section
noncomputable section

namespace Commutators.Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} (a : Model H n)

theorem row_zero : a.row 0 = a.r 0 := by simp [row]

theorem row_ext (U V : H →L[ℂ] H)
    (h : ∀ j < 3*n, a.row j * U = a.row j * V) : U = V := by
  apply a.hext
  intro j hj
  have he := h j hj
  simp only [row, smul_mul_assoc] at he
  exact smul_right_injective _ (pow_ne_zero j (by norm_num : (1 / 2 : ℝ) ≠ 0)) he

theorem row_J (j : ℕ) (hj : j+1 < 3*n) : a.row (j+1) * a.J = a.row j := by
  rw [row, smul_mul_assoc, a.hstep j hj, smul_smul, pow_succ, mul_assoc]
  norm_num [row]

theorem nil : a.J ^ (16*n) = 0 := by
  have kill (j k : ℕ) (hj : j < 3*n) (hk : j < k) : a.row j * a.J ^ k = 0 := by
    induction j generalizing k with
    | zero =>
      cases k with
      | zero => omega
      | succ k => rw [a.row_zero, pow_succ', ← mul_assoc, a.hzero, zero_mul]
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k => rw [pow_succ', ← mul_assoc, a.row_J j hj, ih k (by omega) (by omega)]
  apply a.row_ext
  intro j hj
  rw [mul_zero]
  exact kill j _ hj (by omega)

theorem row_B (j : ℕ) (hj : j+1 < 3*n) : a.row (j+1) * a.B = a.row j := by
  rw [B, mul_add, a.row_J j hj, ← mul_assoc (a.row _) (star _), row, row,
      smul_mul_assoc, a.hrow _ hj, ite_eq_right (by omega), smul_zero, zero_mul, add_zero]

theorem first_B : a.row 0 * a.B = a.u * a.f + a.v * a.h := by
  have hn := a.hn
  rw [a.row_zero, B, mul_add, a.hzero, zero_add, ← mul_assoc, a.hrow 0 (by omega),
    ite_eq_left rfl, one_mul]

theorem delayed (j k : ℕ) (hj : j < 3*n) (hk : j ≤ k) :
    a.row j * a.B^k = a.row 0 * a.B^(k-j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ', ← mul_assoc, a.row_B j hj, ih k (by omega) (by omega),
        Nat.succ_sub_succ_eq_sub]

def x (k : ℕ) := a.X 0 * a.B^k

def y (k : ℕ) := a.Y 0 * a.B^k

theorem delayedX (j k : ℕ) (hj : j < 3*n) (hk : j ≤ k) :
    a.X j * a.B^k = a.x (k-j) := by
  rw [X, mul_assoc, a.delayed j k hj hk, ← mul_assoc]
  rfl

theorem delayedY (j k : ℕ) (hj : j < 3*n) (hk : j ≤ k) :
    a.Y j * a.B^k = a.y (k-j) := by
  rw [Y, mul_assoc, a.delayed j k hj hk, ← mul_assoc]
  rfl

theorem first_X : a.X 0 * a.B = a.f := by
  rw [X, mul_assoc, a.first_B, mul_add, ← mul_assoc, a.huv.star_mul_u, one_mul,
      ← mul_assoc, a.huv.star_u_mul_v, zero_mul, add_zero]

theorem first_Y : a.Y 0 * a.B = a.h := by
  rw [Y, mul_assoc, a.first_B, mul_add, ← mul_assoc, a.huv.star_v_mul_u, zero_mul,
      ← mul_assoc, a.huv.star_mul_v, one_mul, zero_add]

theorem rec_x (k : ℕ) :
    a.x (k+3*n) = (1-star a.s) * a.x (k+n) +
      ∑ j ∈ Finset.range (2*n), (1-a.s) * a.y (k+j+1) := by
  have hn := a.hn
  unfold x
  rw [show k+3*n = (k+3*n-1)+1 by omega, pow_succ', ← mul_assoc, a.first_X,
      f, add_mul, Finset.sum_mul, mul_assoc, a.delayedX _ _ (by omega) (by omega),
      show k+3*n-1-(2*n-1) = k+n by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [mul_assoc, a.delayedY _ _ (by omega) (by omega),
      show k+3*n-1-(3*n-j-2) = k+j+1 by omega]

theorem rec_y (k : ℕ) :
    a.y (k+3*n) = (1-a.s) * a.y (k+n) -
      (1-star a.s) * (a.x (k+2*n) - a.x (k+2*n-1)) := by
  have hn := a.hn
  unfold y
  rw [show k+3*n = (k+3*n-1)+1 by omega, pow_succ', ← mul_assoc, a.first_Y,
      h, sub_mul, mul_assoc, a.delayedY _ _ (by omega) (by omega), mul_assoc,
      sub_mul (a.X _) (a.X _), a.delayedX _ _ (by omega) (by omega), a.delayedX _ _ (by omega) (by omega),
      show k+3*n-1-(2*n-1) = k+n by omega, show k+3*n-1-(n-1) = k+2*n by omega,
      show k+3*n-1-n = k+2*n-1 by omega]
  rfl

theorem row_p (j : ℕ) (hj : j < 3*n) : a.row j * a.p = a.u * a.i := by
  rw [row, p, ← mul_assoc, smul_mul_assoc, a.hg j hj, smul_smul, ← mul_pow]
  norm_num

theorem X_p (j : ℕ) (hj : j < 3*n) : a.X j * a.p = a.i := by
  rw [X, mul_assoc, a.row_p j hj, ← mul_assoc, a.huv.star_mul_u, one_mul]

theorem Y_p (j : ℕ) (hj : j < 3*n) : a.Y j * a.p = 0 := by
  rw [Y, mul_assoc, a.row_p j hj, ← mul_assoc, a.huv.star_v_mul_u, zero_mul]

theorem f_p : a.f * a.p = a.i := by
  have hn := a.hn
  rw [f, add_mul, mul_assoc, a.X_p _ (by omega), sub_mul, a.hsi.star_u_mul_v,
      sub_zero, one_mul, Finset.sum_mul]
  have z : ∑ j ∈ Finset.range (2*n), (1-a.s) * a.Y (3*n-j-2) * a.p = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_assoc, a.Y_p _ (by omega), mul_zero]
  rw [z, add_zero]

theorem h_p : a.h * a.p = 0 := by
  have hn := a.hn
  rw [h, sub_mul, mul_assoc, a.Y_p _ (by omega), mul_zero, mul_assoc, sub_mul (a.X _) (a.X _),
    a.X_p _ (by omega), a.X_p _ (by omega), sub_self, mul_zero, sub_zero]

theorem eigen : a.B * a.p = a.p := by
  apply a.row_ext
  intro j hj
  cases j with
  | zero =>
    rw [← mul_assoc, a.first_B, add_mul, mul_assoc, a.f_p, mul_assoc, a.h_p,
        mul_zero, add_zero, a.row_p 0 hj]
  | succ j =>
    rw [← mul_assoc, a.row_B j hj, a.row_p j (by omega), a.row_p _ hj]

theorem retract : a.q * a.p = 1 := by
  have hn := a.hn
  have hp (k : ℕ) : a.B^k * a.p = a.p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, a.eigen, ih]
  rw [q, mul_assoc, mul_assoc, hp, a.X_p 0 (by omega), a.hsi.star_mul_v]

end Commutators.Model
