module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Interpolation by weighted graph norms

In the cyclic shift construction for the identity alone, the two endpoint
operators are conjugate. A path between them with controlled successive
changes of coordinates can be obtained from weighted sums of two squared
norms. This replaces the complex interpolation argument in Section 4.
-/

noncomputable section
namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Factor a strictly positive operator as a Gram operator, retaining an inverse. -/
theorem factorPositive (P : H →L[ℂ] H) (hP : IsStrictlyPositive P) :
    ∃ T U : H →L[ℂ] H, T * U = 1 ∧ U * T = 1 ∧ star T * T = P := by
  obtain ⟨U, hTU, hUT⟩ :=
    isUnit_iff_exists.mp (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hP)
  refine ⟨CFC.sqrt P, U, hTU, hUT, ?_⟩
  rw [(CFC.sqrt_nonneg P).star_eq, CFC.sqrt_mul_sqrt_self P hP.nonneg]

theorem gram_norm_sq (T : H →L[ℂ] H) (x : H) :
    ‖T x‖ ^ 2 = RCLike.re (inner ℂ ((star T * T) x) x) :=
  T.apply_norm_sq_eq_inner_adjoint_left x

/-- A weighted graph norm can be written as the norm after an invertible linear map. -/
theorem graphFactor (F : H →L[ℂ] H) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ T U : H →L[ℂ] H, T * U = 1 ∧ U * T = 1 ∧
      ∀ x : H, ‖T x‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖F x‖ ^ 2 := by
  have hp : IsStrictlyPositive (a • (1 : H →L[ℂ] H) + b • (star F * F)) :=
    (IsStrictlyPositive.smul ha isStrictlyPositive_one).add_nonneg
      (smul_nonneg hb (star_mul_self_nonneg F))
  obtain ⟨T, U, hTU, hUT, hT⟩ := factorPositive _ hp
  refine ⟨T, U, hTU, hUT, fun x ↦ ?_⟩
  rw [gram_norm_sq T, hT, add_apply,
      smul_apply, smul_apply,
      one_apply_eq_self, inner_add_left,
      inner_smul_left_eq_smul, inner_smul_left_eq_smul, map_add,
      RCLike.smul_re, RCLike.smul_re, ← norm_sq_eq_re_inner, ← gram_norm_sq]

omit [CompleteSpace H] in
private theorem sq_apply_le {S : H →L[ℂ] H} {c : ℝ} (h : ‖S‖ ≤ c) (x : H) :
    ‖S x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))) 2

omit [CompleteSpace H] in
/-- Compare two quadratic forms to bound a right quotient. -/
theorem norm_mul_inv_of_sq_le (S T U : H →L[ℂ] H) (hTU : T * U = 1)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : H, ‖S x‖ ^ 2 ≤ c ^ 2 * ‖T x‖ ^ 2) :
    ‖S * U‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have h' := h (U x)
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp T U, hTU,
      one_apply_eq_self, ← mul_pow] at h'
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp h'

private def weight (L : ℝ) (i : ℕ) : ℝ := ((L ^ i) ^ 2)⁻¹

private theorem weight_pos {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : 0 < weight L i :=
  inv_pos.mpr (pow_pos (pow_pos (lt_of_lt_of_le zero_lt_one hL) i) 2)

private theorem weight_step {L : ℝ} (hL : 1 ≤ L) (i : ℕ) :
    weight L i = L ^ 2 * weight L (i+1) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  unfold weight
  rw [pow_succ L i, mul_pow]
  field_simp


private theorem weight_opp {L : ℝ} (hL : 1 ≤ L) (i : ℕ) :
    weight L (i+1) ≤ L ^ 2 * weight L i := by
  have aux (k : ℕ) : weight L k ≤ L ^ 2 * weight L k :=
    le_mul_of_one_le_left (weight_pos hL k).le (one_le_pow₀ hL)
  exact ((aux (i+1)).trans_eq (weight_step hL i).symm).trans (aux i)

private def energy (F : H →L[ℂ] H) (L : ℝ) (n i : ℕ) (x : H) : ℝ :=
  weight L i * ‖x‖ ^ 2 + weight L (n-i) * ‖F x‖ ^ 2

omit [CompleteSpace H] in
private theorem energy_adj (F : H →L[ℂ] H) {L : ℝ} (hL : 1 ≤ L)
    {n i : ℕ} (hi : i < n) (x : H) :
    energy F L n (i+1) x ≤ L ^ 2 * energy F L n i x ∧
    energy F L n i x ≤ L ^ 2 * energy F L n (i+1) x := by
  have hi' : n - i = n - (i+1) + 1 := by omega
  unfold energy
  rw [hi', mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_right (weight_opp hL i) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (weight_step hL _).le (sq_nonneg _))
  · exact add_le_add (mul_le_mul_of_nonneg_right (weight_step hL i).le (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (weight_opp hL _) (sq_nonneg _))

omit [CompleteSpace H] in
private theorem weight_apply_le {L : ℝ} (hL : 1 ≤ L) {n : ℕ} {S : H →L[ℂ] H}
    (hS : ‖S‖ ≤ L ^ n) (x : H) :
    weight L n * ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hp := pow_pos (pow_pos (lt_of_lt_of_le zero_lt_one hL) n) 2
  exact (inv_mul_le_iff₀ hp).mpr (sq_apply_le hS x)

omit [CompleteSpace H] in
private theorem energy_apply_le {n : ℕ} {K L : ℝ} (hL : 1 ≤ L)
    {A B F : H →L[ℂ] H} (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hBA : B * F = F * A) (i : ℕ) (x : H) :
    energy F L n i (A x) ≤ K ^ 2 * energy F L n i x := by
  have hFX : F (A x) = B (F x) := congrArg (fun S : H →L[ℂ] H ↦ S x) hBA.symm
  unfold energy
  rw [hFX, mul_add, mul_left_comm (K ^ 2) (weight L i),
      mul_left_comm (K ^ 2) (weight L (n-i))]
  exact add_le_add (mul_le_mul_of_nonneg_left (sq_apply_le hA x) (weight_pos hL i).le)
    (mul_le_mul_of_nonneg_left (sq_apply_le hB (F x)) (weight_pos hL _).le)

omit [CompleteSpace H] in
private theorem step_bound {S T U : H →L[ℂ] H} {a b : H → ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hTU : T * U = 1)
    (hS : ∀ x, ‖S x‖ ^ 2 ≤ a x)
    (hT : ∀ x, b x ≤ 2 * ‖T x‖ ^ 2)
    (hadj : ∀ x, a x ≤ L ^ 2 * b x) : ‖S * U‖ ≤ 2 * L := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine norm_mul_inv_of_sq_le S T U hTU (by positivity) fun x ↦ ?_
  calc
    ‖S x‖ ^ 2 ≤ L ^ 2 * b x := (hS x).trans (hadj x)
    _ ≤ L ^ 2 * (2 * ‖T x‖ ^ 2) := mul_le_mul_of_nonneg_left (hT x) (sq_nonneg _)
    _ ≤ (2 * L) ^ 2 * ‖T x‖ ^ 2 := by
      rw [← mul_assoc, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        (sq_nonneg _)

/-- Interpolate conjugate operators in n steps, losing at most a factor
of two in the bound for consecutive changes of coordinates. -/
theorem interpolate (n : ℕ) (hn : 0 < n) (K L : ℝ) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (A B F G : H →L[ℂ] H) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hF : ‖F‖ ≤ L ^ n) (hG : ‖G‖ ≤ L ^ n) (hFG : F * G = 1) (hGF : G * F = 1)
    (hBA : B * F = F * A) :
    ∃ Z U W : ℕ → H →L[ℂ] H, Z 0 = A ∧ Z n = B ∧
      (∀ i ≤ n, ‖Z i‖ ≤ K) ∧ (∀ i < n, ‖U i‖ ≤ 2 * L) ∧ (∀ i < n, ‖W i‖ ≤ 2 * L) ∧
      (∀ i < n, U i * W i = 1) ∧ (∀ i < n, W i * U i = 1) ∧
      (∀ i < n, Z (i+1) = U i * Z i * W i) := by
  -- In the interior, realize the exact graph norm. At the two ends retain
  -- the given changes of coordinates and use the factor-two comparison.
  choose P Q hPQ hQP hP using fun i : ℕ ↦
    graphFactor F (weight L i) (weight L (n-i)) (weight_pos hL i) (weight_pos hL (n-i)).le
  let T (i : ℕ) := if i = 0 then (1 : H →L[ℂ] H) else if i = n then F else P i
  let R (i : ℕ) := if i = 0 then (1 : H →L[ℂ] H) else if i = n then G else Q i
  have hn0 := hn.ne'
  have hTR (i : ℕ) : T i * R i = 1 := by
    by_cases h : i = 0
    · simp [T, R, h]
    by_cases h' : i = n
    · simp [T, R, h', hn0, hFG]
    simp [T, R, h, h', hPQ]
  have hRT (i : ℕ) : R i * T i = 1 := by
    by_cases h : i = 0
    · simp [T, R, h]
    by_cases h' : i = n
    · simp [T, R, h', hn0, hGF]
    simp [T, R, h, h', hQP]
  have hmid (i : ℕ) (hi : i ≠ 0) (hi' : i ≠ n) (x : H) :
      ‖T i x‖ ^ 2 = energy F L n i x := by
    simpa only [T, ite_eq_right hi, ite_eq_right hi', energy] using hP i x
  have compare (i : ℕ) (x : H) :
      ‖T i x‖ ^ 2 ≤ energy F L n i x ∧ energy F L n i x ≤ 2 * ‖T i x‖ ^ 2 := by
    have hw : weight L 0 = 1 := by simp [weight]
    by_cases h : i = 0
    · subst i
      simp only [T, ite_true, one_apply_eq_self, energy, hw, one_mul, Nat.sub_zero]
      exact ⟨le_add_of_nonneg_right (mul_nonneg (weight_pos hL _).le (sq_nonneg _)),
        by rw [two_mul]; exact add_le_add le_rfl (weight_apply_le hL hF x)⟩
    by_cases h' : i = n
    · subst i
      simp only [T, ite_eq_right hn0, ite_true, energy, Nat.sub_self, hw, one_mul]
      have hGx := weight_apply_le hL hG (F x)
      rw [← mul_apply_eq_comp, hGF, one_apply_eq_self] at hGx
      exact ⟨le_add_of_nonneg_left (mul_nonneg (weight_pos hL _).le (sq_nonneg _)),
        by rw [two_mul]; exact add_le_add hGx le_rfl⟩
    rw [← hmid i h h' x]
    exact ⟨le_rfl, le_mul_of_one_le_left (sq_nonneg _) (by norm_num)⟩
  refine ⟨fun i ↦ T i * A * R i, fun i ↦ T (i+1) * R i, fun i ↦ T i * R (i+1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [T, R]
  · simp only [T, R, ite_eq_right hn0, ite_true, ← hBA, mul_assoc, hFG, mul_one]
  · intro i _
    refine norm_mul_inv_of_sq_le (T i * A) (T i) (R i) (hTR i) hK fun x ↦ ?_
    rw [mul_apply_eq_comp]
    by_cases hi : i = 0
    · simpa [T, hi] using sq_apply_le hA x
    by_cases hi' : i = n
    · have hFX : F (A x) = B (F x) := congrArg (fun S : H →L[ℂ] H ↦ S x) hBA.symm
      simpa only [T, ite_eq_right hi, ite_eq_left hi', hFX] using sq_apply_le hB (F x)
    rw [hmid i hi hi', hmid i hi hi']
    exact energy_apply_le hL hA hB hBA i x
  · intro i hi
    exact step_bound hL (hTR i) (fun x ↦ (compare (i+1) x).1)
      (fun x ↦ (compare i x).2) (fun x ↦ (energy_adj F hL hi x).1)
  · intro i hi
    exact step_bound hL (hTR (i+1)) (fun x ↦ (compare i x).1)
      (fun x ↦ (compare (i+1) x).2) (fun x ↦ (energy_adj F hL hi x).2)
  · intro i _
    rw [mul_assoc, ← mul_assoc (R i), hRT, one_mul, hTR]
  · intro i _
    rw [mul_assoc, ← mul_assoc (R (i+1)), hRT, one_mul, hTR]
  · intro i _
    simp only [mul_assoc]
    rw [← mul_assoc (R i) (T i), hRT, one_mul, ← mul_assoc (R i) (T i), hRT, one_mul]

end Commutators
