module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Similarity for a nilpotent operator

We use the finite sum in the proof of the companion lemma in Kovač,
*Commutators close to the identity* (the nilpotent case of Rota's
similarity theorem). We use weight 64 to allow an
extra factor of two in later norm estimates. The commutation statement
makes the change of coordinates compatible with amplification.
-/

namespace Commutators

open scoped CStarAlgebra
open Finset

section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem contraction_of_star_mul_le_one (X : A) (h : star X * X ≤ 1) : ‖X‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).mpr h

omit [PartialOrder A] [StarOrderedRing A] in
/-- The extra identity term comes from index zero. The terminal term vanishes. -/
private theorem nilpotent_gram (V : A) (m : ℕ) (hV : V ^ (m+1) = 0) :
    let G := ∑ i ∈ range (m+1), star (V^i) * V^i
    G = star V * G * V + 1 := by
  let f (i : ℕ) := star (V^i) * V^i
  have h (i : ℕ) : star V * f i * V = f (i+1) := by
    simp only [f, pow_succ, star_mul, mul_assoc]
  change ∑ i ∈ range (m+1), f i = star V * (∑ i ∈ range (m+1), f i) * V + 1
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [h]
  rw [sum_range_succ' f m, sum_range_succ (fun i ↦ f (i+1)) m]
  simp [f, hV]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem nilpotent_gram_bound (W : A) (k : ℕ)
    (hb : ∀ i : ℕ, ‖W ^ i‖ ≤ (8 : ℝ) ^ k) :
    ‖∑ i ∈ range k, star (((8 : ℂ) • W)^i) * ((8 : ℂ) • W)^i‖ ≤
      ((256 : ℝ) ^ k) ^ 2 := by
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  have power (i : ℕ) (hi : i ∈ range k) : ‖((8 : ℂ) • W)^i‖ ≤ (64 : ℝ)^k := by
    rw [smul_pow, norm_smul, norm_pow, h8]
    calc
      _ ≤ (8 : ℝ)^k * 8^k :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le)
          (hb i) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hk : (k : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    _ ≤ ∑ _i ∈ range k, ((64 : ℝ)^k)^2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (power i hi) 2
    _ = (k : ℝ) * ((64 : ℝ)^k)^2 := by simp
    _ ≤ 2^k * ((64 : ℝ)^k)^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ ≤ _ := by
      rw [sq, sq, ← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

private theorem rotaCStar (W : A) (m : ℕ) (hW : W ^ (m+1) = 0)
    (hb : ∀ i : ℕ, ‖W ^ i‖ ≤ (8 : ℝ) ^ (m+1)) :
    ∃ S T : A, S * T = 1 ∧ T * S = 1 ∧
      ‖S‖ ≤ (256 : ℝ) ^ (m+1) ∧ ‖T‖ ≤ (256 : ℝ) ^ (m+1) ∧ ‖S * W * T‖ ≤ 1/8 ∧
      ∀ X : A, Commute W X → Commute (star W) X → Commute S X ∧ Commute T X := by
  let V := (8 : ℂ) • W
  let G := ∑ i ∈ range (m+1), star (V^i) * V^i
  have hV : V ^ (m+1) = 0 := by simp [V, smul_pow, hW]
  have hG : G = star V * G * V + 1 := nilpotent_gram V m hV
  have hpos : 0 ≤ G := sum_nonneg fun _ _ ↦ star_mul_self_nonneg _
  have hlo : 1 ≤ G := by
    conv_rhs => rw [hG]
    exact le_add_of_nonneg_left (star_left_conjugate_nonneg hpos _)
  have hhi : star V * G * V ≤ G := by
    conv_rhs => rw [hG]
    exact le_add_of_nonneg_right zero_le_one
  have hu : IsUnit (CFC.sqrt G) :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr (isStrictlyPositive_one.of_le hlo)
  let S := hu.unit
  let T : A := ↑S⁻¹
  have hS : star (S : A) * (S : A) = G := by
    change star (CFC.sqrt G) * CFC.sqrt G = G
    rw [(CFC.sqrt_nonneg G).star_eq, CFC.sqrt_mul_sqrt_self G hpos]
  have hST : (S : A) * T = 1 := S.mul_inv
  have hT : star T * G * T = 1 := by
    rw [← hS, ← mul_assoc, ← star_mul, hST, star_one, one_mul, hST]
  refine ⟨S, T, hST, S.inv_mul, ?_, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq, ← CStarRing.norm_star_mul_self, hS]
    exact nilpotent_gram_bound W (m+1) hb
  · have hsmall := star_left_conjugate_le_conjugate hlo T
    rw [mul_one, hT] at hsmall
    exact (contraction_of_star_mul_le_one T hsmall).trans
      (one_le_pow₀ (by norm_num))
  · have hsmall := star_left_conjugate_le_conjugate hhi T
    rw [hT] at hsmall
    have hc : ‖(S : A) * V * T‖ ≤ 1 := by
      apply contraction_of_star_mul_le_one
      rw [← hS] at hsmall
      simpa only [star_mul, mul_assoc] using hsmall
    rw [show V = (8 : ℂ) • W from rfl, mul_smul_comm, smul_mul_assoc, norm_smul,
      show ‖(8 : ℂ)‖ = 8 by norm_num] at hc
    linarith
  · intro X hX hX'
    have hVX : Commute V X := hX.smul_left _
    have hvX : Commute (star V) X := by
      rw [show V = (8 : ℂ) • W from rfl, star_smul]
      exact hX'.smul_left _
    have hgX : Commute G X := by
      apply Commute.sum_left
      intro i _
      rw [star_pow]
      exact (hvX.pow_left i).mul_left (hVX.pow_left i)
    have hSX : Commute (S : A) X := by
      change Commute (CFC.sqrt G) X
      rw [CFC.sqrt_eq_cfc]
      exact hgX.cfc_nnreal _
    exact ⟨hSX, hSX.units_inv_left⟩

end

/-- A nilpotent is similar to an operator of norm at most one eighth.
Both coordinate maps commute with every operator commuting with the
nilpotent and its adjoint. -/
theorem rota {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : H →L[ℂ] H) (m : ℕ) (hW : W ^ (m+1) = 0)
    (hb : ∀ i : ℕ, ‖W ^ i‖ ≤ (8 : ℝ) ^ (m+1)) :
    ∃ S T : H →L[ℂ] H, S * T = 1 ∧ T * S = 1 ∧
      ‖S‖ ≤ (256 : ℝ) ^ (m+1) ∧ ‖T‖ ≤ (256 : ℝ) ^ (m+1) ∧ ‖S * W * T‖ ≤ 1/8 ∧
      ∀ X : H →L[ℂ] H, Commute W X → Commute (star W) X → Commute S X ∧ Commute T X :=
  rotaCStar W m hW hb

/-- Remove the eventual idempotent from an operator whose powers stabilize.
The individual powers of the difference have exponential bounds even when
the difference itself has large norm. -/
theorem deflate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A P : H →L[ℂ] H) (m : ℕ) (hA : ‖A‖ ≤ 3) (hP : P = A^(m+1)) (hAP : A * P = P) :
    (A-P)^(m+1) = 0 ∧ ∀ i : ℕ, ‖(A-P)^i‖ ≤ (8 : ℝ)^(m+1) := by
  have fixP (i : ℕ) : A^i * P = P := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hAP, ih]
  have hPP : P * P = P := by
    conv_lhs => lhs; rw [hP]
    exact fixP _
  have hPA : P * A = P := by
    calc P * A = A * P := by rw [hP, ← pow_succ, ← pow_succ']
         _ = P := hAP
  have powers (i : ℕ) : (A-P)^(i+1) = A^(i+1) - P := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ _ (i+1), ih, sub_mul, mul_sub, mul_sub, hPA, hPP, fixP,
        sub_self, sub_zero, ← pow_succ]
  have vanish : (A-P)^(m+1) = 0 := by rw [powers, ← hP, sub_self]
  refine ⟨vanish, fun i ↦ ?_⟩
  cases i with
  | zero =>
    rw [pow_zero]
    exact ((CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl).trans
      (one_le_pow₀ (by norm_num))
  | succ i =>
    rcases le_total (m+1) (i+1) with hi | hi
    · rw [pow_eq_zero_of_le hi vanish, norm_zero]
      positivity
    have est (j : ℕ) (hj : j ≤ m) : ‖A^(j+1)‖ ≤ (3 : ℝ)^(m+1) :=
      (norm_pow_le' A (Nat.succ_pos j)).trans <|
        (pow_le_pow_left₀ (norm_nonneg A) hA _).trans <|
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)
    rw [powers, hP]
    calc
      _ ≤ ‖A^(i+1)‖ + ‖A^(m+1)‖ := norm_sub_le _ _
      _ ≤ 3^(m+1) + 3^(m+1) := add_le_add (est i (Nat.le_of_succ_le_succ hi)) (est m le_rfl)
      _ ≤ 2^(m+1) * (3 : ℝ)^(m+1) := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right
          (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Commutators
