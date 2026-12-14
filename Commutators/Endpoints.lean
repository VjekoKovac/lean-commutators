module

public import Commutators.Data
public import Commutators.Rota
public import Commutators.Trade

@[expose] public section

/-!
# The endpoints of the similarity path

Deflate the stable summand of the second companion. For both remaining
nilpotents, Rota's change of coordinates commutes with the amplification.
The resulting trade uses just one amplification on each side.
-/

namespace Commutators

/-- An absolute upper bound for the base of exponential growth of the
endpoint changes of coordinates and their inverses. -/
noncomputable def scale : ℝ := 1000 * (256 : ℝ)^96

theorem scale_ge : 1 ≤ scale :=
  one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 1000) (one_le_pow₀ (by norm_num))

private theorem scale_bound (n : ℕ) (hn : 1 ≤ n) :
    1000 * ((256 : ℝ)^(16*n))^6 ≤ scale^n := by
  rw [scale, mul_pow, ← pow_mul, ← pow_mul,
    show 16 * n * 6 = 96 * n by omega]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg (by norm_num) _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem shrink (W : H →L[ℂ] H)
    (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) (hn : 1 ≤ n)
    (hW : W^(16*n) = 0) (hb : ∀ i : ℕ, ‖W^i‖ ≤ (8 : ℝ)^(16*n))
    (hcomm : ∀ X, Commute W (φ X)) :
    ∃ S T : H →L[ℂ] H, S * T = 1 ∧ T * S = 1 ∧
      ‖S‖ ≤ (256 : ℝ)^(16*n) ∧ ‖T‖ ≤ (256 : ℝ)^(16*n) ∧
      ‖S * W * T‖ ≤ 1 / 8 ∧ ∀ X, Commute T (φ X) := by
  have hm : 16*n-1+1 = 16*n := by omega
  obtain ⟨S, T, hST, hTS, hS, hT, hs, hc⟩ :=
    rota W (16*n-1) (by rwa [hm]) (by rwa [hm])
  rw [hm] at hS hT
  refine ⟨S, T, hST, hTS, hS, hT, hs, fun X ↦ (hc (φ X) (hcomm X) ?_).2⟩
  rw [commute_star_comm, ← map_star]
  exact hcomm _

/-- Two bounded operators related by a controlled similarity, with their
difference exponentially close to the identity. -/
theorem endpoints (hH : ¬ Module.Finite ℂ H) (n : ℕ) (hn : 1 ≤ n) (c : Companion H n) :
    ∃ A₀ B₀ F G : H →L[ℂ] H, F * G = 1 ∧ G * F = 1 ∧ B₀ * F = F * A₀ ∧
      ‖A₀ - B₀ - 1‖ ≤ 128 * (1/2 : ℝ)^n ∧ ‖A₀‖ ≤ 13 ∧ ‖B₀‖ ≤ 13 ∧
      ‖F‖ ≤ scale ^ n ∧ ‖G‖ ≤ scale ^ n := by
  have hm : 16*n-1+1 = 16*n := by omega
  have an := deflate c.A 0 (16*n-1) c.hA (by rw [hm, c.hnil]) (by rw [mul_zero])
  rw [sub_zero, hm] at an
  have bn := deflate c.B (c.p * c.q) (16*n-1) c.hB (by rw [hm, c.hid])
    (by rw [← mul_assoc, c.hBp])
  rw [hm] at bn
  obtain ⟨S, T, hST, hTS, hS, hT, hsmall, hcT⟩ :=
    shrink c.A c.φ n hn an.1 an.2 (fun X ↦ (c.hcomm X).1)
  have hc (X : H →L[ℂ] H) : Commute (c.B - c.p * c.q) (c.φ X) := by
    rw [← c.hid]
    exact (c.hcomm X).2.sub_left ((c.hcomm X).2.pow_left _)
  obtain ⟨U, V, hUV, hVU, hU, hV, hsmall', hcV⟩ :=
    shrink _ c.φ n hn bn.1 bn.2 hc
  have h8 : (8 : ℝ)^(16*n) ≤ (256 : ℝ)^(16*n) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨A₀, B₀, F, G, hFG, hGF, hbase, herr, hA, hB, hF, hG⟩ :=
    trade hH c.A c.B c.p c.q S T U V c.φ _ ((256 : ℝ)^(16*n))
      c.hA c.hB c.hd c.hqp c.hBp c.hqB c.hint hST hTS hUV hVU hsmall hsmall'
      (fun X ↦ ⟨hcT X, hcV X⟩) (one_le_pow₀ (by norm_num)) (c.hp.trans h8) (c.hq.trans h8)
      hS hT hU hV
  refine ⟨A₀, B₀, F, G, hFG, hGF, hbase, ?_, hA, hB, hF.trans (scale_bound n hn),
    hG.trans (scale_bound n hn)⟩
  rw [← mul_assoc, show (4 : ℝ) * 32 = 128 by norm_num] at herr
  exact herr

end Commutators
