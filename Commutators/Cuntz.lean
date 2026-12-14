module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite Cuntz families on an arbitrary infinite-dimensional Hilbert space

Adapted from Jacob (@Jac0xb), c85a-norm-bound-lean, commit
7c12274da164abad86083eacdfd0a8f87063189d, Apache-2.0, files
`C85a/Basic.lean`, `C85a/MatrixCollapse.lean` and `C85a/HilbertCuntz.lean`.
Here the embedding lemmas are generalized to arbitrary index types and the
two-element case is derived from the finite-family version.
-/

noncomputable section

namespace Commutators

/-- Two elements satisfying the Cuntz relations used throughout the paper. -/
structure IsCuntzPair {A : Type*} [Ring A] [StarRing A] (u v : A) : Prop where
  star_mul_u : star u * u = 1
  star_mul_v : star v * v = 1
  star_u_mul_v : star u * v = 0
  star_v_mul_u : star v * u = 0
  range_sum : u * star u + v * star v = 1

/-- The finite analogue of the Cuntz relations. -/
structure IsCuntzFamily {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [StarRing A] (s : ι → A) : Prop where
  star_mul_eq : ∀ i j, star (s i) * s j = if i = j then 1 else 0
  sum_range : ∑ i, s i * star (s i) = 1

open Cardinal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem hilbertBasis_index_infinite {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hH : ¬ Module.Finite ℂ H) : Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let _ : Finite ι := hfin
  let _ : Fintype ι := Fintype.ofFinite ι
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private theorem infinite_fin_prod_equiv (n : ℕ) (hn : 0 < n)
    (ι : Type*) [Infinite ι] : Nonempty (Fin n × ι ≃ ι) := by
  rw [← Cardinal.eq, Cardinal.mk_prod]
  have hncard : (n : Cardinal) ≤ #ι :=
    (show (n : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).le.trans
    (Cardinal.aleph0_le_mk ι)
  have hmul := Cardinal.mul_eq_right (Cardinal.aleph0_le_mk ι) hncard
    (by simpa using hn.ne')
  simpa using hmul

def basisEmbedding {ι : Type*} (b : HilbertBasis ι ℂ H)
    {β : Type*} [DecidableEq β] (e : β × ι ≃ ι) (i : β) : H →ₗᵢ[ℂ] H :=
  let f : ι → ι := fun j ↦ e (i, j)
  let hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2
  ((b.orthonormal.comp f hf).orthogonalFamily.linearIsometry).comp
    b.repr.toLinearIsometry

theorem basisEmbedding_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {β : Type*} [DecidableEq β] (e : β × ι ≃ ι) (i : β) (j : ι) :
    basisEmbedding b e i (b j) = b (e (i, j)) := by
  classical
  simp [basisEmbedding, HilbertBasis.repr_self,
    OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

theorem adjoint_basisEmbedding_apply_basis {ι : Type*}
    (b : HilbertBasis ι ℂ H) {β : Type*} [DecidableEq β] (e : β × ι ≃ ι)
    (i k : β) (j : ι) :
    (basisEmbedding b e i).toContinuousLinearMap.adjoint (b (e (k, j))) =
      if i = k then b j else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (i, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp only [e.injective.eq_iff, Prod.mk.injEq, true_and]
    change (if l = j then 1 else 0) = b.repr (b j) l
    rw [b.repr_self]
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  · simp only [hik, ↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (k, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp [e.injective.eq_iff, Prod.mk.injEq, hik]

private theorem basisEmbedding_cuntzFamily {ι : Type*}
    (b : HilbertBasis ι ℂ H) {n : ℕ} (e : Fin n × ι ≃ ι) :
    IsCuntzFamily (fun i ↦ (basisEmbedding b e i).toContinuousLinearMap) := by
  classical
  constructor
  · intro i k
    by_cases hik : i = k
    · subst k
      simp only [↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      exact LinearIsometry.adjoint_comp_self (basisEmbedding b e i)
    · simp only [hik, ↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext_on
        (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
          rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
          simp)
      rintro _ ⟨j, rfl⟩
      simp [basisEmbedding_apply_basis, adjoint_basisEmbedding_apply_basis, hik]
  · simp_rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext_on
      (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
        rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
        simp)
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
    simp only [sum_apply, mul_apply_eq_comp,
      adjoint_basisEmbedding_apply_basis]
    rw [Finset.sum_eq_single k]
    · simp [basisEmbedding_apply_basis]
    · intro i _ hik
      simp only [hik, ↓reduceIte]
      simp
    · simp

/-- An infinite-dimensional Hilbert space has a Cuntz family of every positive finite size. -/
theorem exists_cuntzFamily_fin (n : ℕ) (hn : 0 < n)
    (hH : ¬ Module.Finite ℂ H) :
    ∃ s : Fin n → (H →L[ℂ] H), IsCuntzFamily s := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let _ : Infinite ι := hilbertBasis_index_infinite b hH
  let e : Fin n × ι ≃ ι := (infinite_fin_prod_equiv n hn ι).some
  exact ⟨fun i ↦ (basisEmbedding b e i).toContinuousLinearMap,
    basisEmbedding_cuntzFamily b e⟩


/-- Every infinite-dimensional complex Hilbert space supports a Cuntz pair. -/
theorem exists_cuntzPair_of_not_module_finite (hH : ¬ Module.Finite ℂ H) :
    ∃ u v : H →L[ℂ] H, IsCuntzPair u v := by
  obtain ⟨s, hs⟩ := exists_cuntzFamily_fin 2 (by decide) hH
  refine ⟨s 0, s 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs.star_mul_eq]
  · simp [hs.star_mul_eq]
  · simp [hs.star_mul_eq]
  · simp [hs.star_mul_eq]
  · simpa [Fin.sum_univ_two] using hs.sum_range

end Commutators
