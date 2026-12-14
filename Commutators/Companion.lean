module

public import Commutators.Amplify
public import Commutators.Bounds
public import Commutators.Delay
public import Commutators.Equivariance
public import Commutators.Stability

/-!
# Realizing the companion construction on the input space

The countable amplification supplies the two ways of pairing coordinates.
The finite amplification supplies the rows of the weighted shift. Both are
constructed from a Hilbert basis of the original space.
-/

@[expose] public section

namespace Commutators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every space in Theorem 1 supports the companion construction at every
integer scale at least six. No separability assumption is needed. -/
theorem exists_companion (hH : ¬ Module.Finite ℂ H) (n : ℕ) (hn : 6 ≤ n) :
    Nonempty (Companion H n) := by
  obtain ⟨u, v, s, i, ψ, huv, hsi, hψ⟩ := exists_amplification hH
  obtain ⟨r, J, θ, hJ, hr, hzero, hstep, hrow, hext, hθ, hcomm, g, hg, hgn⟩ :=
    delay hH n (by omega)
  let a : Model H n := ⟨hn, u, v, s, i, ψ, huv, hsi, hψ, r, J, θ, g, hJ, hr,
    hzero, hstep, hrow, hext, hθ, hcomm, hg, hgn⟩
  obtain ⟨hd, hB, hp, hq⟩ := a.bounds
  obtain ⟨hint, hcomm'⟩ := a.equivariance
  exact ⟨⟨a.J, a.B, a.p, a.q, a.φ, a.hJ.trans (by norm_num), hB, hd, a.nil,
    a.stable _ (by omega), a.retract, a.eigen, a.left_eigen, hp, hq, hint, hcomm'⟩⟩

end Commutators
