module

public import Commutators.TradeDefs
public import Commutators.Fixed
public import Mathlib.Tactic.Ring

/-!
# Norm estimates for the comparison of translates

Triangle inequalities for the three-block matrices suffice, because the
number of blocks in this part of the proof is independent of the scale.
-/

@[expose] public section

namespace Commutators.Trade

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {u v : H →L[ℂ] H}

private theorem isometry_bound {a : H →L[ℂ] H} (ha : star a * a = 1) : ‖a‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, ha, one_pow]
  exact ContinuousLinearMap.norm_id_le

theorem norms (h : IsCuntzPair u v) : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 :=
  ⟨isometry_bound h.star_mul_u, isometry_bound h.star_mul_v⟩

private theorem corner (a b T : H →L[ℂ] H) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * T * star b‖ ≤ ‖T‖ := by
  have ht := (norm_mul_le a T).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((norm_star b).le.trans hb)).trans ht)

private theorem diag_bound (h : IsCuntzPair u v) (A B : H →L[ℂ] H) :
    ‖diag u v A B‖ ≤ ‖A‖ + ‖B‖ := by
  obtain ⟨hu, hv⟩ := norms h
  exact (norm_add_le _ _).trans (add_le_add (corner _ _ _ hu hu) (corner _ _ _ hv hv))

private theorem three_bound (h : IsCuntzPair u v) (A B C : H →L[ℂ] H) :
    ‖three u v A B C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
  (diag_bound h _ _).trans (add_le_add (diag_bound h A B) le_rfl)

/-- The coordinate comparison has two nonzero error blocks, both `(A-B)*Z`. -/
theorem endpoint_norms (h : IsCuntzPair u v) (A B Z : H →L[ℂ] H) (d : ℝ)
    (hA : ‖A‖ ≤ 3) (hB : ‖B‖ ≤ 3) (hd : ‖A - B‖ ≤ d) (hZ : ‖Z‖ ≤ 2) :
    ‖three u v (A * Z) (-(B * Z)) 0 - (three u v (B * Z) (-(A * Z)) 0 - 1) - 1‖ ≤ 4 * d ∧
    ‖three u v (A * Z) (-(B * Z)) 0‖ ≤ 13 ∧
    ‖three u v (B * Z) (-(A * Z)) 0 - 1‖ ≤ 13 := by
  have product (T : H →L[ℂ] H) (b : ℝ) (ht : ‖T‖ ≤ b) : ‖T * Z‖ ≤ b * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul ht hZ (norm_nonneg _) ((norm_nonneg _).trans ht))
  have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨?_, ?_, ?_⟩
  · have he : three u v (A * Z) (-(B * Z)) 0 - (three u v (B * Z) (-(A * Z)) 0 - 1) - 1 =
        three u v ((A-B) * Z) ((A-B) * Z) 0 := by
      simp only [three, diag, sub_mul, mul_sub, mul_neg, neg_mul, mul_add, add_mul, mul_zero, zero_mul]
      abel
    rw [he]
    apply (three_bound h _ _ _).trans
    rw [norm_zero]
    linarith [product _ _ hd]
  · apply (three_bound h _ _ _).trans
    rw [norm_neg, norm_zero]
    linarith [product _ _ hA, product _ _ hB]
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (three_bound h _ _ _) hI).trans
    rw [norm_neg, norm_zero]
    linarith [product _ _ hA, product _ _ hB]

private theorem exchange_bound (h : IsCuntzPair u v) (p q : H →L[ℂ] H) (L : ℝ)
    (hL : 1 ≤ L) (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) :
    ‖exchange (u * u) (u * v) v p q‖ ≤ 5 * L ^ 2 := by
  obtain ⟨hu, hv⟩ := norms h
  have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ha := (norm_mul_le u u).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hu)
  have hb := (norm_mul_le u v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hu)
  have hc : ‖u * u * star (u * u)‖ ≤ 1 := by
    simpa only [mul_one] using (corner _ _ 1 ha ha).trans hI
  have hpq := (norm_mul_le p q).trans
    (mul_le_mul hp hq (norm_nonneg _) (zero_le_one.trans hL))
  have hd := (corner _ _ (1 - p*q) hb hb).trans
    ((norm_sub_le _ _).trans (add_le_add hI hpq))
  have he := (corner _ _ p hb hv).trans hp
  have hf := (corner _ _ q hv hb).trans hq
  unfold exchange
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hc hd)) he)) hf).trans (by nlinarith))

/-- The similarity and its inverse are polynomially bounded in the norms of
the original coordinate maps. -/
theorem sim_norms (h : IsCuntzPair u v) (p q S T U V : H →L[ℂ] H) (L : ℝ)
    (hL : 1 ≤ L) (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) (hS : ‖S‖ ≤ L) (hT : ‖T‖ ≤ L)
    (hU : ‖U‖ ≤ L) (hV : ‖V‖ ≤ L) (hxx : flip u v * flip u v = 1) :
    let J := exchange (u*u) (u*v) v p q
    let k := J * (three u v T V 1 * flip u v * three u v S U 1) * J
    let y := diag u v (flip u v) 1
    ‖y * k‖ ≤ 1000 * L^6 ∧ ‖k * y‖ ≤ 1000 * L^6 := by
  have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hf : ‖flip u v‖ ≤ 1 := by
    have hs : star (flip u v) = flip u v := by
      simp [flip, star_mul, add_comm]
    exact isometry_bound (by rw [hs, hxx])
  have hJ := exchange_bound h p q L hL hp hq
  have h₁ := (three_bound h T V 1).trans
    (show ‖T‖ + ‖V‖ + ‖(1 : H →L[ℂ] H)‖ ≤ 3 * L by linarith)
  have h₂ := (three_bound h S U 1).trans
    (show ‖S‖ + ‖U‖ + ‖(1 : H →L[ℂ] H)‖ ≤ 3 * L by linarith)
  have hy : ‖diag u v (flip u v) 1‖ ≤ 2 := (diag_bound h _ _).trans (by linarith)
  have prod {X Y : H →L[ℂ] H} {a b : ℝ} (hx : ‖X‖ ≤ a) (hy' : ‖Y‖ ≤ b) :
      ‖X * Y‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hk := prod (prod hJ (prod (prod h₁ hf) h₂)) hJ
  have hcost : 2 * (5 * L ^ 2 * (3 * L * 1 * (3 * L)) * (5 * L ^ 2)) ≤ 1000 * L^6 := by
    calc
      _ = 450 * L^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨(prod hy hk).trans hcost, (prod hk hy).trans ((mul_comm _ _).le.trans hcost)⟩

end Commutators.Trade
