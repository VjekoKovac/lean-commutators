module

public import Commutators.Cuntz
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Stabilization of the two companion coordinates

Differencing the first recurrence telescopes its moving sum. Substitution
from the second recurrence leaves a multiple of the unilateral shift.
The left inverse of that shift then forces the second coordinate to vanish.
-/

namespace Commutators

variable {A : Type*} [Ring A] [StarRing A]

omit [StarRing A] in
private theorem moving_sum (s : A) (y : ℕ → A) (k n : ℕ) :
    (∑ j ∈ Finset.range (2*n), (1-s) * y (k+n+1+j+1)) -
    (∑ j ∈ Finset.range (2*n), (1-s) * y (k+n+j+1)) =
      (1-s) * y (k+3*n+1) - (1-s) * y (k+n+1) := by
  rw [← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun j ↦ (1-s) * y (k+n+j+1)) (2*n)
  rw [show k+n+2*n = k+3*n by omega, Nat.add_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [show k+n+1+j = k+n+(j+1) by omega]

/-- After a linear number of steps the companion state is constant and
its only surviving coordinate belongs to the range of the second isometry. -/
theorem stabilize (n : ℕ) (hn : 1 ≤ n) (s i : A) (hs : IsCuntzPair s i)
    (x y : ℕ → A)
    (hx : ∀ k, x (k+3*n) = (1-star s) * x (k+n) +
      ∑ j ∈ Finset.range (2*n), (1-s) * y (k+j+1))
    (hy : ∀ k, y (k+3*n) = (1-s) * y (k+n) -
      (1-star s) * (x (k+2*n) - x (k+2*n-1))) :
    ∀ t, 10*n ≤ t → x t = i * (star i * x (16*n)) ∧ y t = 0 := by
  have diff (k : ℕ) : x (k+4*n+1) - x (k+4*n) = -(s * y (k+3*n+1)) := by
    have d := congrArg₂ (· - ·) (hx (k+n+1)) (hx (k+n))
    rw [show k+n+1+3*n = k+4*n+1 by omega, show k+n+3*n = k+4*n by omega,
        show k+n+1+n = k+2*n+1 by omega, show k+n+n = k+2*n by omega,
        add_sub_add_comm, moving_sum s y k n, ← mul_sub] at d
    have e := hy (k+1)
    rw [show k+1+3*n = k+3*n+1 by omega, show k+1+n = k+n+1 by omega,
        show k+1+2*n = k+2*n+1 by omega, Nat.add_sub_cancel] at e
    rw [d, eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq'.mp e), sub_mul, one_mul, sub_mul, one_mul]
    abel
  have yz (k : ℕ) : y (k+5*n+1) = 0 := by
    have e := hy (k+2*n+1)
    rw [show k+2*n+1+3*n = k+5*n+1 by omega, show k+2*n+1+n = k+3*n+1 by omega,
        show k+2*n+1+2*n = k+4*n+1 by omega, Nat.add_sub_cancel, diff,
        mul_neg, sub_neg_eq_add, ← mul_assoc, ← add_mul, sub_mul, one_mul,
        hs.star_mul_u, sub_add_sub_cancel, sub_self, zero_mul] at e
    exact e
  have y0 (t : ℕ) (ht : 5*n+1 ≤ t) : y t = 0 := by
    rw [show t = (t-(5*n+1))+5*n+1 by omega]
    exact yz _
  have xconst (t : ℕ) (ht : 6*n ≤ t) : x t = x (6*n) := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have d := diff (t-4*n)
      rw [show t-4*n+4*n = t by omega, y0 _ (by omega), mul_zero, neg_zero] at d
      exact (sub_eq_zero.mp d).trans ih
  have hx0 := hx (6*n)
  rw [xconst _ (by omega), xconst (6*n+n) (by omega),
      Finset.sum_eq_zero (fun j _ ↦ by rw [y0 _ (by omega), mul_zero]),
      add_zero, sub_mul, one_mul] at hx0
  have hkill : star s * x (6*n) = 0 := (sub_eq_self.mp hx0.symm)
  have hproj := congrArg (fun z : A ↦ z * x (6*n)) hs.range_sum
  change (s * star s + i * star i) * x (6*n) = 1 * x (6*n) at hproj
  rw [add_mul, mul_assoc, hkill, mul_zero, zero_add, mul_assoc, one_mul] at hproj
  intro t ht
  refine ⟨?_, y0 t (by omega)⟩
  rw [xconst t (by omega), xconst (16*n) (by omega), hproj]

end Commutators
