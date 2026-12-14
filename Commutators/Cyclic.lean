module

public import Commutators.Cuntz
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The cyclic shift in Section 4

We use a partition of the Hilbert space into orthogonal copies of itself.
This realizes the weighted cyclic shift and its inverse on the original space.
The norm estimate below comes directly from the sum of squared component norms.
-/

@[expose] public section

namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsCuntzFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ι → H →L[ℂ] H}

theorem component_norms (hs : IsCuntzFamily s) (x : H) :
    ∑ i, ‖star (s i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx := congrArg (fun T : H →L[ℂ] H ↦ T x) hs.sum_range
  simp only [sum_apply, mul_apply_eq_comp,
    one_apply_eq_self, ContinuousLinearMap.star_eq_adjoint] at hx
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rw [← map_sum, ← inner_sum, hx]

theorem block_row (hs : IsCuntzFamily s) (ht : IsCuntzFamily t)
    (A : H →L[ℂ] H) (B : ι → H →L[ℂ] H) (hA : ∀ i, A * s i = t i * B i) (i : ι) :
    star (t i) * A = B i * star (s i) := by
  calc
    star (t i) * A = star (t i) * (A * ∑ j, s j * star (s j)) := by
      rw [hs.sum_range, mul_one]
    _ = ∑ j, (star (t i) * t j) * B j * star (s j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc A, hA]
      simp only [mul_assoc]
    _ = B i * star (s i) := by simp [ht.star_mul_eq]

/-- An operator carrying each source summand into the corresponding target
summand has norm bounded by a uniform bound for its blocks. -/
theorem norm_le_of_blocks (hs : IsCuntzFamily s) (ht : IsCuntzFamily t)
    (A : H →L[ℂ] H) (B : ι → H →L[ℂ] H) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ i, ‖B i‖ ≤ K) (hA : ∀ i, A * s i = t i * B i) :
    ‖A‖ ≤ K := by
  apply A.opNorm_le_bound hK
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hK (norm_nonneg x))
  rw [← ht.component_norms (A x), mul_pow, ← hs.component_norms x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(star (t i) * A) x‖ ^ 2 ≤ _
  rw [hs.block_row ht A B hA, mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((B i).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))) 2

theorem block_column (hs : IsCuntzFamily s) (t B : ι → H →L[ℂ] H) (i : ι) :
    (∑ j, t j * B j * star (s j)) * s i = t i * B i := by
  simp [Finset.sum_mul, mul_assoc, hs.star_mul_eq]

end IsCuntzFamily

/-- Assemble the cyclic shift and the reverse shift weighted by the diagonal.
Each error block is one prescribed consecutive difference. -/
theorem cyclic (hH : ¬ Module.Finite ℂ H) (n : ℕ)
    (Z U W : Fin (n+1) → H →L[ℂ] H) (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hZ : ∀ i, ‖Z i‖ ≤ K * (n + 1 : ℝ))
    (hU : ∀ i, ‖U i‖ ≤ K) (hW : ∀ i, ‖W i‖ ≤ K)
    (_hUW : ∀ i, U i * W i = 1) (hWU : ∀ i, W i * U i = 1)
    (hE : ∀ i, ‖Z (i+1) - U i * Z i * W i - 1‖ ≤ δ) :
    ∃ D X : H →L[ℂ] H,
      ‖D * X - X * D - 1‖ ≤ δ ∧ ‖D‖ * ‖X‖ ≤ K ^ 3 * (n + 1 : ℝ) := by
  obtain ⟨s, hs⟩ := exists_cuntzFamily_fin (n+1) (Nat.succ_pos n) hH
  let t (i : Fin (n+1)) := s (i+1)
  have ht : IsCuntzFamily t := by
    constructor
    · intro i j
      simp [t, hs.star_mul_eq]
    · exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1)))
        (fun i ↦ s i * star (s i))).trans hs.sum_range
  let X := ∑ i, t i * U i * star (s i)
  let D := ∑ i, s i * (Z i * W i) * star (t i)
  have hX (i) : X * s i = t i * U i := hs.block_column t U i
  have hD (i) : D * t i = s i * (Z i * W i) :=
    ht.block_column s (fun j ↦ Z j * W j) i
  have hDX (i) : D * X * s i = s i * Z i := by
    rw [mul_assoc, hX, ← mul_assoc, hD, mul_assoc, mul_assoc, hWU, mul_one]
  refine ⟨D, X, ?_, ?_⟩
  · apply ht.norm_le_of_blocks ht _ _ δ hδ hE
    intro i
    have h₁ : D * X * t i = t i * Z (i+1) := hDX (i+1)
    rw [sub_mul, sub_mul, h₁, mul_assoc X, hD, ← mul_assoc X, hX, one_mul]
    simp only [mul_sub, mul_one, mul_assoc]
  · have hX' := hs.norm_le_of_blocks ht X U K hK hU hX
    have hD' : ‖D‖ ≤ K * (n + 1 : ℝ) * K :=
      ht.norm_le_of_blocks hs D (fun i ↦ Z i * W i) _ (by positivity)
        (fun i ↦ (norm_mul_le _ _).trans (mul_le_mul (hZ i) (hW i) (norm_nonneg _)
          (by positivity))) hD
    exact (mul_le_mul hD' hX' (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Commutators
