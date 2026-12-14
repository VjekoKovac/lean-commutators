module

public import Commutators.Model

/-!
# Intertwining of the companion operators

The amplified operator acts on the multiplicity space. Every coefficient of
the companion construction preserves this action. The two maps to and from
the stable subspace use the original representation on their outer ends.
-/

@[expose] public section

namespace Commutators.Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ}

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def Intertwines (σ τ : Op H →⋆ₐ[ℂ] Op H) (A : Op H) :=
  ∀ Z, A * σ Z = τ Z * A

namespace Intertwines

variable {σ τ ρ : Op H →⋆ₐ[ℂ] Op H} {A B : Op H}

private theorem one (σ : Op H →⋆ₐ[ℂ] Op H) : Intertwines σ σ 1 :=
  fun _ => by rw [one_mul, mul_one]

private theorem mul (ha : Intertwines τ ρ A) (hb : Intertwines σ τ B) :
    Intertwines σ ρ (A * B) := by
  intro Z
  rw [mul_assoc, hb Z, ← mul_assoc, ha Z, mul_assoc]

private theorem add (ha : Intertwines σ τ A) (hb : Intertwines σ τ B) :
    Intertwines σ τ (A + B) := by
  intro Z
  rw [add_mul, mul_add, ha Z, hb Z]

private theorem sub (ha : Intertwines σ τ A) (hb : Intertwines σ τ B) :
    Intertwines σ τ (A - B) := by
  intro Z
  rw [sub_mul, mul_sub, ha Z, hb Z]

private theorem adj (ha : Intertwines σ τ A) : Intertwines τ σ (star A) := by
  intro Z
  simpa only [star_mul, map_star, star_star] using congrArg star (ha (star Z)).symm

private theorem powers (ha : Intertwines σ σ A) (k : ℕ) : Intertwines σ σ (A^k) :=
  fun Z => (show Commute A (σ Z) from ha Z).pow_left k

private theorem sums {F : ℕ → Op H} {k : ℕ}
    (h : ∀ j < k, Intertwines σ τ (F j)) :
    Intertwines σ τ (∑ j ∈ Finset.range k, F j) := by
  intro Z
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj) Z

end Intertwines

/-- The diagonal amplification commutes with the two operators and
intertwines the original action through the inclusion and projection. -/
theorem equivariance (a : Model H n) :
    (∀ Z, a.φ Z * a.p = a.p * Z ∧ a.q * a.φ Z = Z * a.q) ∧
    (∀ Z, Commute a.J (a.φ Z) ∧ Commute a.B (a.φ Z)) := by
  let ι := StarAlgHom.id ℂ (Op H)
  have hn := a.hn
  have hu : Intertwines a.ψ a.ψ a.u := fun Z => (a.hψ Z).1
  have hv : Intertwines a.ψ a.ψ a.v := fun Z => (a.hψ Z).2.1
  have hs : Intertwines a.ψ a.ψ a.s := fun Z => (a.hψ Z).2.2.1
  have hi : Intertwines ι a.ψ a.i := fun Z => (a.hψ Z).2.2.2.symm
  have hr (j : ℕ) (hj : j < 3*n) : Intertwines a.φ a.ψ (a.r j) :=
    fun Z => a.hθ (a.ψ Z) j hj
  have hg : Intertwines a.ψ a.φ a.g := by
    intro Z
    apply a.hext
    intro j hj
    rw [← mul_assoc, ← mul_assoc, a.hg j hj, hr j hj Z, mul_assoc, a.hg j hj]
    simp
  have hrow (j : ℕ) (hj : j < 3*n) : Intertwines a.φ a.ψ (a.row j) := by
    intro Z
    rw [row, smul_mul_assoc, mul_smul_comm, hr j hj Z]
  have hx (j : ℕ) (hj : j < 3*n) : Intertwines a.φ a.ψ (a.X j) :=
    hu.adj.mul (hrow j hj)
  have hy (j : ℕ) (hj : j < 3*n) : Intertwines a.φ a.ψ (a.Y j) :=
    hv.adj.mul (hrow j hj)
  have hd := (Intertwines.one a.ψ).sub hs
  have he := (Intertwines.one a.ψ).sub hs.adj
  have hf : Intertwines a.φ a.ψ a.f := by
    unfold f
    refine (he.mul (hx _ (by omega))).add (Intertwines.sums ?_)
    exact fun j hj => hd.mul (hy _ (by omega))
  have hh : Intertwines a.φ a.ψ a.h :=
    (hd.mul (hy (2*n-1) (by omega))).sub
      (he.mul ((hx (n-1) (by omega)).sub (hx n (by omega))))
  have hJ : Intertwines a.φ a.φ a.J := fun Z => a.hcomm (a.ψ Z)
  have hB : Intertwines a.φ a.φ a.B :=
    hJ.add ((hr 0 (by omega)).adj.mul ((hu.mul hf).add (hv.mul hh)))
  have hp : Intertwines ι a.φ a.p := hg.mul (hu.mul hi)
  have hq : Intertwines a.φ ι a.q := hi.adj.mul ((hx 0 (by omega)).mul (hB.powers _))
  exact ⟨fun Z => ⟨(hp Z).symm, hq Z⟩, fun Z => ⟨hJ Z, hB Z⟩⟩

end Commutators.Model
