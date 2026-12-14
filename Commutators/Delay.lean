module

public import Commutators.Cyclic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# The finite delay shift and its rows

The nilpotent shift with weights two is the conjugated forward shift in
Section 2. We construct its coordinate maps directly on the original Hilbert
space. The operator `g` inserts a geometric progression in these coordinates.
-/

@[expose] public section

noncomputable section

namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsCuntzFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → H →L[ℂ] H}

theorem rows_ext (hs : IsCuntzFamily s) (X Y : H →L[ℂ] H)
    (h : ∀ i, star (s i) * X = star (s i) * Y) : X = Y := by
  calc
    X = (∑ i, s i * star (s i)) * X := by rw [hs.sum_range, one_mul]
    _ = (∑ i, s i * star (s i)) * Y := by simp only [Finset.sum_mul, mul_assoc, h]
    _ = Y := by rw [hs.sum_range, one_mul]

theorem norm_le_one (hs : IsCuntzFamily s) (i : ι) : ‖s i‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, hs.star_mul_eq, ite_eq_left rfl, one_pow]
  exact ContinuousLinearMap.norm_id_le

/-- The diagonal amplification in the given family. -/
def diagonalHom (hs : IsCuntzFamily s) : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun X := ∑ i, s i * X * star (s i)
  map_zero' := by simp
  map_one' := by simp [hs.sum_range]
  map_add' X Y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_mul' X Y := by
    apply hs.rows_ext
    intro i
    have row (T : H →L[ℂ] H) : star (s i) * (∑ j, s j * T * star (s j)) =
        T * star (s i) :=
      hs.block_row hs _ (fun _ ↦ T) (hs.block_column s (fun _ ↦ T)) i
    rw [row, ← mul_assoc, row, mul_assoc X (star (s i)), row, mul_assoc]
  commutes' z := by
    simp [Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum, hs.sum_range]
  map_star' X := by simp [star_sum, star_mul, mul_assoc]

theorem diagonal_row (hs : IsCuntzFamily s) (X : H →L[ℂ] H) (i : ι) :
    star (s i) * hs.diagonalHom X = X * star (s i) :=
  hs.block_row hs _ (fun _ ↦ X) (hs.block_column s (fun _ ↦ X)) i

end IsCuntzFamily

private theorem geometric_sum_bound (m : ℕ) :
    (∑ i : Fin m, (2:ℝ) ^ i.val) ≤ (2:ℝ) ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ)^j)]
  have he := geom_sum_mul (2 : ℝ) m
  norm_num at he
  rw [he]
  exact sub_le_self _ zero_le_one

/-- Realization of the weighted shift on `3*n` coordinates. -/
theorem delay (hH : ¬ Module.Finite ℂ H) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : ℕ → H →L[ℂ] H) (J : H →L[ℂ] H)
      (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)),
      ‖J‖ ≤ 2 ∧ (∀ j < 3*n, ‖r j‖ ≤ 1) ∧ r 0 * J = 0 ∧
      (∀ j, j+1 < 3*n → r (j+1) * J = (2:ℝ) • r j) ∧
      (∀ j < 3*n, r j * star (r 0) = if j = 0 then 1 else 0) ∧
      (∀ X Y, (∀ j < 3*n, r j * X = r j * Y) → X = Y) ∧
      (∀ X j, j < 3*n → r j * φ X = X * r j) ∧ (∀ X, Commute J (φ X)) ∧
      (∃ g : H →L[ℂ] H, (∀ j < 3*n, r j * g = (2:ℝ)^j • (1 : H →L[ℂ] H)) ∧
        ‖g‖ ≤ (2:ℝ)^(3*n)) := by
  have hn' : 0 < 3*n := by omega
  let _ : NeZero (3*n) := ⟨hn'.ne'⟩
  obtain ⟨s, hs⟩ := exists_cuntzFamily_fin (3*n) hn' hH
  let t (i : Fin (3*n)) := s (i+1)
  have ht : IsCuntzFamily t := by
    constructor
    · intro i j
      simp [t, hs.star_mul_eq]
    · exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (3*n)))
        (fun i ↦ s i * star (s i))).trans hs.sum_range
  let B (i : Fin (3*n)) := if i+1 = 0 then 0 else (2:ℝ) • (1 : H →L[ℂ] H)
  let J := ∑ i, t i * B i * star (s i)
  have hJ (i) : J * s i = t i * B i := hs.block_column t B i
  have hrow (i) : star (s (i+1)) * J = B i * star (s i) := hs.block_row ht J B hJ i
  let r (j : ℕ) := if h : j < 3*n then star (s ⟨j,h⟩) else 0
  have hr (j : ℕ) (hj : j < 3*n) : r j = star (s ⟨j, hj⟩) := dite_eq_left hj
  have hr₀ : r 0 = star (s 0) := hr 0 hn'
  refine ⟨r, J, hs.diagonalHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hs.norm_le_of_blocks ht J B 2 (by norm_num) _ hJ
    intro i
    dsimp [B]
    split
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  · intro j hj
    rw [hr j hj, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact hs.norm_le_one _
  · rw [hr₀]
    simpa [B] using hrow (-1)
  · intro j hj
    have hj' : j < 3*n := by omega
    let i : Fin (3*n) := ⟨j, hj'⟩
    have hi : i+1 = ⟨j+1, hj⟩ := Fin.ext (Fin.val_add_one_of_lt' (i := i) hj)
    have hne : (⟨j+1, hj⟩ : Fin (3*n)) ≠ 0 := by
      intro h
      simpa using congrArg Fin.val h
    rw [hr (j+1) hj, hr j hj', ← hi, hrow]
    simp [B, hi, hne, i]
  · intro j hj
    rw [hr j hj, hr₀, star_star, hs.star_mul_eq]
    simp [Fin.ext_iff]
  · intro X Y he
    apply hs.rows_ext
    intro i
    simpa [hr i.val i.isLt] using he i.val i.isLt
  · intro X j hj
    rw [hr j hj, hs.diagonal_row]
  · intro X
    change J * hs.diagonalHom X = hs.diagonalHom X * J
    apply ht.rows_ext
    intro i
    dsimp only [t]
    rw [← mul_assoc, ← mul_assoc, hrow, hs.diagonal_row, mul_assoc, hs.diagonal_row,
      mul_assoc, hrow]
    by_cases hi : i + 1 = 0 <;> simp [B, hi]
  · refine ⟨∑ i, (2:ℝ)^i.val • s i, ?_, ?_⟩
    · intro j hj
      rw [hr j hj, Finset.mul_sum]
      simp [hs.star_mul_eq]
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (geometric_sum_bound _))
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hs.norm_le_one _)

end Commutators
