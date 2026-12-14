module

public import Commutators.Cuntz

@[expose] public section

/-!
# Countable amplification

Write the original Hilbert space as the orthogonal sum of countably many
copies of itself. On these copies the diagonal representation of B(H)
commutes with even and odd reindexing and with the forward shift. The
inclusion of the zeroth copy intertwines this representation with the
original one. This construction works for arbitrary Hilbert dimension.
-/

noncomputable section

namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace Amplify

open Cardinal

private abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

private abbrev Seq (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2

private theorem indices (ι : Type*) [Infinite ι] : Nonempty (ℕ × ι ≃ ι) := by
  rw [← Cardinal.eq, Cardinal.mk_prod]
  simp

private theorem blocks (hH : ¬ Module.Finite ℂ H) :
    ∃ V : ℕ → H →ₗᵢ[ℂ] H, IsHilbertSum ℂ (fun _ : ℕ => H) V ∧
      ∀ A B : Op H, (∀ n, A * (V n).toContinuousLinearMap = B * (V n).toContinuousLinearMap) →
        A = B := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let _ : Infinite ι := hilbertBasis_index_infinite b hH
  let e := (indices ι).some
  let V := basisEmbedding b e
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set H) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    simp
  refine ⟨V, IsHilbertSum.mk ?_ ?_, ?_⟩
  · intro j k hjk x y
    have hz : (V j).toContinuousLinearMap.adjoint * (V k).toContinuousLinearMap = 0 := by
      apply ContinuousLinearMap.ext_on hd
      rintro _ ⟨l, rfl⟩
      simp [V, basisEmbedding_apply_basis, adjoint_basisEmbedding_apply_basis, hjk]
    change inner ℂ ((V j).toContinuousLinearMap x) ((V k).toContinuousLinearMap y) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp, hz]
    simp
  · rw [← b.dense_span]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
    exact (le_iSup (fun i => LinearMap.range (V i).toLinearMap) k)
      ⟨b j, basisEmbedding_apply_basis b e k j⟩
  · intro A B h
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
    simpa [V, basisEmbedding_apply_basis] using DFunLike.congr_fun (h k) (b j)

omit [CompleteSpace H] in
private theorem component_le (X : Op H) (f : Seq H) (j : ℕ) :
    ‖X (f j)‖ ≤ ‖((‖X‖ : ℂ) • f : Seq H) j‖ := by
  change ‖X (f j)‖ ≤ ‖(‖X‖ : ℂ) • f j‖
  simpa [norm_smul] using X.le_opNorm (f j)

private def diagonal (X : Op H) : Op (Seq H) :=
  let T : Seq H →ₗ[ℂ] Seq H :=
    { toFun := fun f => ⟨fun j => X (f j),
        (lp.memℓp ((‖X‖ : ℂ) • f : Seq H)).mono' (component_le X f)⟩
      map_add' := by
        intro f g
        ext j
        exact map_add X (f j) (g j)
      map_smul' := by
        intro c f
        ext j
        exact map_smul X c (f j) }
  T.mkContinuous ‖X‖ fun f => by
    have h : ‖T f‖ ≤ ‖((‖X‖ : ℂ) • f : Seq H)‖ :=
      lp.norm_mono (by norm_num) (component_le X f)
    rw [norm_smul] at h
    simpa using h

omit [CompleteSpace H] in
@[simp] private theorem diagonal_apply (X : Op H) (f : Seq H) (j : ℕ) :
    diagonal X f j = X (f j) := rfl

private def diagonalHom : Op H →⋆ₐ[ℂ] Op (Seq H) where
  toFun := diagonal
  map_zero' := by ext f j; simp
  map_one' := by ext f j; simp
  map_add' X Y := by ext f j; simp
  map_mul' X Y := by ext f j; simp
  commutes' z := by ext f j; simp [Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    simp [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left]

variable {V : ℕ → H →ₗᵢ[ℂ] H}

private theorem diagonal_exists (hV : IsHilbertSum ℂ (fun _ : ℕ => H) V) :
    ∃ φ : Op H →⋆ₐ[ℂ] Op H, ∀ X n, φ X * (V n).toContinuousLinearMap =
      (V n).toContinuousLinearMap * X := by
  let e := hV.linearIsometryEquiv
  refine ⟨e.symm.conjStarAlgEquiv.toStarAlgHom.comp diagonalHom, ?_⟩
  intro X n
  ext x
  have ha (v : H) : e.symm (lp.single 2 n v) = V n v :=
    hV.linearIsometryEquiv_symm_apply_single v
  have hb : diagonal X (lp.single 2 n x) = lp.single 2 n (X x) := by
    ext j
    by_cases hj : j = n
    · subst j; simp
    · simp [hj]
  change e.symm (diagonal X (e (V n x))) = V n (X x)
  rw [← ha x, e.apply_symm_apply, hb, ha]

private theorem shift_exists (hV : IsHilbertSum ℂ (fun _ : ℕ => H) V)
    (f : ℕ → ℕ) (hf : Function.Injective f) :
    ∃ s : Op H, star s * s = 1 ∧
      ∀ n, s * (V n).toContinuousLinearMap = (V (f n)).toContinuousLinearMap := by
  let e := hV.linearIsometryEquiv
  let T := (hV.OrthogonalFamily.comp hf).linearIsometry
  let S := T.comp e.toLinearIsometry
  refine ⟨S.toContinuousLinearMap, ?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact LinearIsometry.adjoint_comp_self S
  · intro n
    ext x
    have ha : e.symm (lp.single 2 n x) = V n x := hV.linearIsometryEquiv_symm_apply_single x
    change T (e (V n x)) = V (f n) x
    rw [← ha, e.apply_symm_apply]
    exact (hV.OrthogonalFamily.comp hf).linearIsometry_apply_single x

private theorem split_ranges {W : ℕ → Op H}
    (hW : ∀ A B : Op H, (∀ n, A * W n = B * W n) → A = B)
    {p q : Op H} (hp : star p * p = 1) (hq : star q * q = 1)
    (hpq : star p * q = 0)
    (cover : ∀ k, (∃ n, W k = p * W n) ∨ ∃ x, W k = q * x) :
    IsCuntzPair p q := by
  have hqp : star q * p = 0 := by simpa using congrArg star hpq
  refine ⟨hp, hq, hpq, hqp, hW _ _ ?_⟩
  intro k
  rcases cover k with (⟨n, hn⟩ | ⟨x, hx⟩)
  · rw [hn, add_mul, mul_assoc p, mul_assoc q, ← mul_assoc (star p),
      ← mul_assoc (star q), hp, hqp]
    simp
  · rw [hx, add_mul, mul_assoc p, mul_assoc q, ← mul_assoc (star p),
      ← mul_assoc (star q), hpq, hq]
    simp

private theorem eq_zero {W : ℕ → Op H}
    (hW : ∀ A B : Op H, (∀ n, A * W n = B * W n) → A = B)
    {p x : Op H} (h : ∀ m, star (p * W m) * x = 0) : star p * x = 0 := by
  apply star_injective
  apply hW
  intro m
  have hz := congrArg star (h m)
  simpa [star_mul, mul_assoc] using hz

omit [CompleteSpace H] in
private theorem commutes {W : ℕ → Op H}
    (hW : ∀ A B : Op H, (∀ n, A * W n = B * W n) → A = B)
    {p X Y : Op H} {f : ℕ → ℕ} (h : ∀ n, p * W n = W (f n))
    (hY : ∀ n, Y * W n = W n * X) : Commute p Y := by
  apply hW
  intro n
  rw [mul_assoc, mul_assoc, hY, ← mul_assoc, h, hY]

end Amplify

open Amplify in
/-- Countable amplification on the same Hilbert space, with two reindexings,
a unilateral shift and the zeroth-coordinate inclusion. -/
theorem exists_amplification (hH : ¬ Module.Finite ℂ H) :
    ∃ (u v s i : H →L[ℂ] H) (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)),
      IsCuntzPair u v ∧ IsCuntzPair s i ∧
        ∀ X, Commute u (φ X) ∧ Commute v (φ X) ∧ Commute s (φ X) ∧ φ X * i = i * X := by
  obtain ⟨V, hV, hW⟩ := blocks hH
  let W := fun n => (V n).toContinuousLinearMap
  have ho : ∀ j k, j ≠ k → star (W j) * W k = 0 := by
    intro j k hjk
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext x
    refine ext_inner_left ℂ fun y => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    exact hV.OrthogonalFamily hjk y x
  obtain ⟨φ, hφ⟩ := diagonal_exists hV
  obtain ⟨u, hu, eu⟩ := shift_exists hV (fun n => 2 * n) (by intro a b h; dsimp at h; omega)
  obtain ⟨v, hv, ev⟩ := shift_exists hV (fun n => 2 * n + 1) (by intro a b h; dsimp at h; omega)
  obtain ⟨s, hs, es⟩ := shift_exists hV Nat.succ Nat.succ_injective
  refine ⟨u, v, s, W 0, φ, split_ranges hW hu hv ?_ ?_, split_ranges hW hs ?_ ?_ ?_,
    fun X => ⟨commutes hW eu (hφ X), commutes hW ev (hφ X), commutes hW es (hφ X), hφ X 0⟩⟩
  · apply hW
    intro n
    rw [mul_assoc, ev, zero_mul]
    apply Amplify.eq_zero hW
    intro m
    rw [eu]
    exact ho _ _ (by omega)
  · intro k
    rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with hk | hk
    · exact Or.inl ⟨k / 2, by rw [eu, ← hk]⟩
    · exact Or.inr ⟨W (k / 2), by
        change W k = v * (V (k / 2)).toContinuousLinearMap
        rw [ev, ← hk]⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact LinearIsometry.adjoint_comp_self (V 0)
  · apply Amplify.eq_zero hW
    intro m
    rw [es]
    exact ho _ _ (by omega)
  · rintro (_ | k)
    · exact Or.inr ⟨1, (mul_one _).symm⟩
    · exact Or.inl ⟨k, (es k).symm⟩

end Commutators
