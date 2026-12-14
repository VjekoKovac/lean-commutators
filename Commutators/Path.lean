module

public import Commutators.Cyclic
public import Commutators.Interpolation
public import Mathlib.Tactic.Linarith

/-!
# Closing the interpolated path

Translate the diagonal by one at every step. On the first `n` edges the
changes of coordinates transport the unshifted part exactly. The closing
edge has weight one and carries the whole error.
-/

@[expose] public section

namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A uniformly bounded pair of similar endpoints approximately differing
by the identity gives an approximate commutator. The cost is linear in the
number of steps over which the similarity is distributed. -/
theorem from_path (hH : ¬ Module.Finite ℂ H)
    (n : ℕ) (hn : 0 < n) (K L : ℝ) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (A B F G : H →L[ℂ] H) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hF : ‖F‖ ≤ L ^ n) (hG : ‖G‖ ≤ L ^ n)
    (hFG : F * G = 1) (hGF : G * F = 1) (hBA : B * F = F * A)
    (δ : ℝ) (hδ : 0 ≤ δ) (hwrap : ‖A - B - 1‖ ≤ δ) :
    ∃ D X : H →L[ℂ] H, ‖D * X - X * D - 1‖ ≤ (n + 1 : ℝ) * δ ∧
      ‖D‖ * ‖X‖ ≤ (K + 2 * L + 1) ^ 3 * (n + 1 : ℝ) := by
  obtain ⟨Z, U, W, h0, hn', hZ, hU, hW, hUW, hWU, hstep⟩ :=
    interpolate n hn K L hK hL A B F G hA hB hF hG hFG hGF hBA
  let T (i : Fin (n+1)) : H →L[ℂ] H := (n + 1 : ℂ) • Z i.val + (i.val : ℂ) • 1
  let P (i : Fin (n+1)) := if i.val < n then U i.val else 1
  let Q (i : Fin (n+1)) := if i.val < n then W i.val else 1
  have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add,
      Nat.cast_one]
  have hL0 : 0 ≤ L := by linarith
  refine cyclic hH n T P Q (K + 2 * L + 1) ((n + 1 : ℝ) * δ)
    (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hi' : (i.val : ℝ) ≤ n := by exact_mod_cast hi
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, hnorm, Complex.norm_natCast]
    calc
      _ ≤ (n + 1 : ℝ) * K + (n : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hZ _ hi) (by positivity))
          (mul_le_mul hi' hI (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg hL0 (Nat.cast_nonneg (α := ℝ) n)]
  · intro i
    dsimp [P]
    split
    · exact (hU _ ‹_›).trans (by linarith)
    · exact hI.trans (by linarith)
  · intro i
    dsimp [Q]
    split
    · exact (hW _ ‹_›).trans (by linarith)
    · exact hI.trans (by linarith)
  · intro i
    by_cases hi : i.val < n
    · simpa only [P, Q, ite_eq_left hi] using hUW i.val hi
    · simp [P, Q, hi]
  · intro i
    by_cases hi : i.val < n
    · simpa only [P, Q, ite_eq_left hi] using hWU i.val hi
    · simp [P, Q, hi]
  · intro i
    by_cases hi : i.val < n
    · have hsucc := Fin.val_add_one_of_lt (show i < Fin.last n from hi)
      have hd : T (i + 1) = P i * T i * Q i + 1 := by
        simp only [T, P, Q, ite_eq_left hi, hsucc, hstep i.val hi, Nat.cast_add, Nat.cast_one,
          mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, hUW i.val hi,
          add_smul, one_smul, add_assoc]
      rw [hd, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    · have hilast : i = Fin.last n :=
        Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi))
      subst i
      have hd : T (Fin.last n + 1) - P (Fin.last n) * T (Fin.last n) * Q (Fin.last n) - 1 =
          (n + 1 : ℂ) • (A - B - 1) := by
        simp only [T, P, Q, Fin.last_add_one, Fin.val_last, Fin.val_zero,
          lt_self_iff_false, ite_false, h0, hn', one_mul, mul_one, Nat.cast_zero,
          zero_smul, add_zero]
        rw [smul_sub, smul_sub, add_smul _ _ (1 : H →L[ℂ] H), one_smul,
          sub_add_eq_sub_sub, sub_add_eq_sub_sub]
      rw [hd, norm_smul, hnorm]
      exact mul_le_mul_of_nonneg_left hwrap (by positivity)

end Commutators
