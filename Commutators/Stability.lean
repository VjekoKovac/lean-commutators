module

public import Commutators.Recurrence
public import Commutators.Rows

/-!
# Stabilized powers of the companion

After the zeroth row stabilizes, the remaining rows do so within the
length of the delay bank. Their common input coordinate is exactly `q`.
-/

@[expose] public section

namespace Commutators.Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} (a : Model H n)

theorem first_stable (k : ℕ) (hk : 10*n ≤ k) :
    a.row 0 * a.B^k = a.u * a.i * a.q := by
  have hn := a.hn
  obtain ⟨hx,hy⟩ := stabilize n (by omega) a.s a.i a.hsi a.x a.y a.rec_x a.rec_y k hk
  calc
    _ = (a.u * star a.u + a.v * star a.v) * (a.row 0 * a.B^k) := by
      rw [a.huv.range_sum, one_mul]
    _ = a.u * a.x k + a.v * a.y k := by simp only [x, y, X, Y, add_mul, mul_assoc]
    _ = _ := by rw [hx, hy, mul_zero, add_zero, ← mul_assoc]; rfl

theorem stable (k : ℕ) (hk : 13*n ≤ k) : a.B^k = a.p * a.q := by
  apply a.row_ext
  intro j hj
  rw [a.delayed j k hj (by omega), a.first_stable _ (by omega), ← mul_assoc, a.row_p j hj]

theorem left_eigen : a.q * a.B = a.q := by
  have eq : a.p * a.q * a.B = a.p * a.q := by
    calc
      _ = a.B^(16*n+1) := by rw [pow_succ, a.stable (16*n) (by omega)]
      _ = _ := a.stable _ (by omega)
  calc
    _ = a.q * (a.p * a.q * a.B) := by rw [← mul_assoc, ← mul_assoc, a.retract, one_mul]
    _ = _ := by rw [eq, ← mul_assoc, a.retract, one_mul]

end Commutators.Model
