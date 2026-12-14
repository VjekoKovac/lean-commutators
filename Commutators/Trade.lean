module

public import Commutators.TradeBounds

/-!
# Comparing one operator and its translate

A fixed point replaces the countable absorption in §3 for the identity
translation. Inside a Cuntz decomposition with columns `u*u, u*v, v`, first
undo the two similarities. Next, exchange the distinguished summand of the
second block with the third block. On the first two blocks we are left with
the two close operators, with opposite signs.
-/

@[expose] public section

namespace Commutators
namespace Trade

section Algebra
variable {R : Type*} [Ring R] [StarRing R]

variable {u v : R} (h : IsCuntzPair u v)
include h

private theorem ext₂ {X Y : R} (hu : X * u = Y * u) (hv : X * v = Y * v) : X = Y := by
  calc
    X = X * (u * star u + v * star v) := by rw [h.range_sum, mul_one]
    _ = Y * (u * star u + v * star v) := by rw [mul_add, mul_add, ← mul_assoc, hu,
      ← mul_assoc X, hv, mul_assoc, mul_assoc]
    _ = Y := by rw [h.range_sum, mul_one]

private theorem ext₃ {X Y : R} (ha : X * (u * u) = Y * (u * u))
    (hb : X * (u * v) = Y * (u * v)) (hc : X * v = Y * v) : X = Y := by
  apply ext₂ h _ hc
  apply ext₂ h
  · simpa only [mul_assoc] using ha
  · simpa only [mul_assoc] using hb

private theorem d₁ (X Y : R) : diag u v X Y * u = u * X := by
  simp [diag, add_mul, mul_assoc, h.star_mul_u, h.star_v_mul_u]

private theorem d₂ (X Y : R) : diag u v X Y * v = v * Y := by
  simp [diag, add_mul, mul_assoc, h.star_mul_v, h.star_u_mul_v]

private theorem diag_mul (X Y U V : R) :
    diag u v X Y * diag u v U V = diag u v (X * U) (Y * V) := by
  apply ext₂ h
  · rw [mul_assoc, d₁ h, ← mul_assoc, d₁ h, d₁ h, mul_assoc]
  · rw [mul_assoc, d₂ h, ← mul_assoc, d₂ h, d₂ h, mul_assoc]

private theorem diag_one : diag u v 1 1 = 1 := by
  simpa [diag] using h.range_sum

private theorem three_mul (X Y Z U V W : R) :
    three u v X Y Z * three u v U V W = three u v (X * U) (Y * V) (Z * W) := by
  unfold three
  rw [diag_mul h, diag_mul h]

private theorem three_one : three u v 1 1 1 = 1 := by
  rw [three, diag_one h, diag_one h]

private theorem flip_left : flip u v * u = v := by
  simp [flip, add_mul, mul_assoc, h.star_mul_u, h.star_v_mul_u]

private theorem flip_right : flip u v * v = u := by
  simp [flip, add_mul, mul_assoc, h.star_mul_v, h.star_u_mul_v]

private theorem flip_sq : flip u v * flip u v = 1 := by
  apply ext₂ h
  · rw [mul_assoc, flip_left h, flip_right h, one_mul]
  · rw [mul_assoc, flip_right h, flip_left h, one_mul]

private theorem flip_neg (X : R) :
    flip u v * diag u v (X - 1) (-X) = (-diag u v (X - 1) (-X) - 1) * flip u v := by
  apply ext₂ h
  · rw [mul_assoc, d₁ h, ← mul_assoc, flip_left h, mul_assoc, flip_left h,
      sub_mul, neg_mul, d₂ h, one_mul, mul_sub, mul_one, mul_neg, neg_neg]
  · rw [mul_assoc, d₂ h, ← mul_assoc, flip_right h, mul_assoc, flip_right h,
      sub_mul, neg_mul, d₁ h, one_mul, mul_sub, mul_one, mul_neg]
    abel

private theorem inner_flip_neg (X Y : R) :
    diag u v (flip u v) 1 * (-three u v X (-Y) 0) =
      three u v Y (-X) 0 * diag u v (flip u v) 1 := by
  have he : flip u v * diag u v X (-Y) = -(diag u v Y (-X) * flip u v) := by
    apply ext₂ h
    · rw [mul_assoc, d₁ h, ← mul_assoc, flip_left h, neg_mul, mul_assoc,
        flip_left h, d₂ h, mul_neg, neg_neg]
    · rw [mul_assoc, d₂ h, ← mul_assoc, flip_right h, neg_mul, mul_assoc,
        flip_right h, d₁ h, mul_neg]
  unfold three
  rw [mul_neg, diag_mul h, diag_mul h, he]
  simp [diag]

private theorem three_col (X Y Z : R) :
    three u v X Y Z * (u * u) = u * u * X ∧
    three u v X Y Z * (u * v) = u * v * Y ∧
    three u v X Y Z * v = v * Z := by
  unfold three
  refine ⟨?_, ?_, d₂ h _ _⟩
  · rw [← mul_assoc, d₁ h, mul_assoc, d₁ h, mul_assoc]
  · rw [← mul_assoc, d₁ h, mul_assoc, d₂ h, mul_assoc]

private theorem exchange_col (p q : R) :
    exchange (u * u) (u * v) v p q * (u * u) = u * u ∧
    exchange (u * u) (u * v) v p q * (u * v) = u * v * (1 - p * q) + v * q ∧
    exchange (u * u) (u * v) v p q * v = u * v * p := by
  have h₁ : star u * (u * u) = u := by rw [← mul_assoc, h.star_mul_u, one_mul]
  have h₂ : star u * (u * v) = v := by rw [← mul_assoc, h.star_mul_u, one_mul]
  have h₃ : star v * (u * u) = 0 := by rw [← mul_assoc, h.star_v_mul_u, zero_mul]
  have h₄ : star v * (u * v) = 0 := by rw [← mul_assoc, h.star_v_mul_u, zero_mul]
  simp [exchange, add_mul, star_mul, mul_assoc, h₁, h₂, h₃, h₄,
    h.star_mul_u, h.star_mul_v, h.star_u_mul_v, h.star_v_mul_u]

private theorem exchange_sq (p q : R) (hqp : q * p = 1) :
    exchange (u * u) (u * v) v p q * exchange (u * u) (u * v) v p q = 1 := by
  obtain ⟨ha, hb, hc⟩ := exchange_col h p q
  apply ext₃ h
  · rw [mul_assoc, ha, ha, one_mul]
  · rw [mul_assoc, hb, mul_add, ← mul_assoc, hb, ← mul_assoc _ v q, hc, one_mul]
    have he : q * (1 - p * q) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hqp, one_mul, sub_self]
    have he' : (1 - p * q) * (1 - p * q) = 1 - p * q := by
      rw [sub_mul, one_mul, mul_assoc p, he, mul_zero, sub_zero]
    rw [add_mul, mul_assoc _ q, he, mul_zero, add_zero, mul_assoc _ (1 - p * q), he',
      mul_sub, mul_one, mul_assoc _ p, sub_add_cancel]
  · rw [mul_assoc, hc, ← mul_assoc, hb, one_mul]
    have he : (1 - p * q) * p = 0 := by rw [sub_mul, one_mul, mul_assoc, hqp, mul_one, sub_self]
    rw [add_mul, mul_assoc _ (1 - p * q), he, mul_zero, zero_add, mul_assoc v, hqp, mul_one]

/-- The involution trades the extra copy of `Z` for the eigenvalue summand of `B`. -/
private theorem exchange_intertwine (X B Y Z p q : R)
    (hqp : q * p = 1) (hBp : B * p = p) (hqB : q * B = q)
    (hYp : Y * p = p * Z) (hqY : q * Y = Z * q) :
    exchange (u * u) (u * v) v p q * three u v X (-((B - p * q) * Y)) (-Z) =
      three u v X (-(B * Y)) 0 * exchange (u * u) (u * v) v p q := by
  obtain ⟨ha, hb, hc⟩ := exchange_col h p q
  obtain ⟨ha₀, hb₀, hc₀⟩ := three_col h X (-((B - p * q) * Y)) (-Z)
  obtain ⟨ha₁, hb₁, hc₁⟩ := three_col h X (-(B * Y)) 0
  have hp : B * Y * p = p * Z := by rw [mul_assoc, hYp, ← mul_assoc, hBp]
  have hq : q * ((B - p * q) * Y) = 0 := by
    rw [← mul_assoc, mul_sub, hqB, ← mul_assoc q, hqp, one_mul, sub_self, zero_mul]
  have he : (1 - p * q) * ((B - p * q) * Y) = B * Y * (1 - p * q) := by
    rw [sub_mul, one_mul, mul_assoc p, hq, mul_zero, sub_zero, sub_mul, mul_sub,
      mul_one, ← mul_assoc (B * Y), hp, mul_assoc p, mul_assoc p, hqY]
  apply ext₃ h
  · rw [mul_assoc, ha₀, ← mul_assoc, ha, mul_assoc _ _ (u * u), ha, ha₁]
  · rw [mul_assoc, hb₀, ← mul_assoc, hb, mul_assoc _ _ (u * v), hb, mul_add,
      ← mul_assoc _ (u * v), hb₁, ← mul_assoc _ v q, hc₁]
    rw [mul_neg, add_mul, mul_assoc _ q, hq, mul_zero, add_zero,
      mul_assoc _ (1 - p * q), he, mul_neg, neg_mul, zero_mul, add_zero,
      mul_assoc _ (B * Y)]
  · rw [mul_assoc, hc₀, ← mul_assoc, hc, mul_assoc _ _ v, hc,
      ← mul_assoc _ (u * v), hb₁, mul_neg, mul_neg, neg_mul, mul_assoc _ (B * Y),
      hp, mul_assoc _ p]

private theorem unscale (A B Y Z p q S T U V : R)
    (hTS : T * S = 1) (hVU : V * U = 1) (hT : Commute T Y) (hV : Commute V Y) :
    three u v T V 1 *
        three u v (S * A * T * Y) (-(U * (B - p * q) * V * Y)) (-Z) =
      three u v (A * Y) (-((B - p * q) * Y)) (-Z) * three u v T V 1 := by
  rw [three_mul h, three_mul h, one_mul, mul_one, mul_neg, neg_mul]
  simp only [← mul_assoc, hTS, hVU, one_mul]
  rw [mul_assoc A, hT.eq, mul_assoc (B - p * q) V, hV.eq, mul_assoc A,
    mul_assoc (B - p * q)]

omit h [StarRing R] in
private theorem transport (X Y x M N : R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hXY : M * X = Y * M) (hxx : x * x = 1) (hx : x * X = (-X - 1) * x) :
    (M * x * N) * (M * x * N) = 1 ∧
      (M * x * N) * Y = (-Y - 1) * (M * x * N) := by
  have hYX : N * Y = X * N := calc
    N * Y = N * (Y * M) * N := by rw [mul_assoc N, mul_assoc Y, hMN, mul_one]
    _ = X * N := by rw [← hXY, ← mul_assoc, hNM, one_mul]
  have hsub : M * (-X - 1) = (-Y - 1) * M := by
    rw [mul_sub, mul_neg, hXY, sub_mul, neg_mul, one_mul, mul_one]
  constructor
  · rw [← mul_assoc, ← mul_assoc, mul_assoc _ N M, hNM, mul_one, mul_assoc M x x,
      hxx, mul_one, hMN]
  · rw [mul_assoc _ N Y, hYX, ← mul_assoc, mul_assoc M x X, hx, ← mul_assoc,
      hsub, mul_assoc (-Y - 1), mul_assoc (-Y - 1)]

/-- Two successive transports carry the sign reversal from the outer swap
to the final two blocks. The last swap gives the translation. -/
private theorem algebra (A B Y Z p q S T U V : R)
    (hqp : q * p = 1) (hBp : B * p = p) (hqB : q * B = q)
    (hYp : Y * p = p * Z) (hqY : q * Y = Z * q)
    (hST : S * T = 1) (hTS : T * S = 1) (hUV : U * V = 1) (hVU : V * U = 1)
    (hT : Commute T Y) (hV : Commute V Y)
    (hz : Z - 1 = u * (S * A * T * Y) * star u - v * (U * (B - p * q) * V * Y) * star v) :
    let J := exchange (u * u) (u * v) v p q
    let k := J * (three u v T V 1 * flip u v * three u v S U 1) * J
    let y := diag u v (flip u v) 1
    (y * k) * (k * y) = 1 ∧ (k * y) * (y * k) = 1 ∧
    (three u v (B * Y) (-(A * Y)) 0 - 1) * (y * k) =
      (y * k) * three u v (A * Y) (-(B * Y)) 0 := by
  have hz' : diag u v (S * A * T * Y) (-(U * (B - p * q) * V * Y)) = Z - 1 := by
    rw [hz, diag, mul_neg, neg_mul, ← sub_eq_add_neg]
  have hflip :
      flip u v * three u v (S * A * T * Y) (-(U * (B - p * q) * V * Y)) (-Z) =
      (-three u v (S * A * T * Y) (-(U * (B - p * q) * V * Y)) (-Z) - 1) * flip u v := by
    rw [three, hz', flip_neg h]
  have hMN : three u v T V 1 * three u v S U 1 = 1 := by
    rw [three_mul h, hTS, hVU, one_mul, three_one h]
  have hNM : three u v S U 1 * three u v T V 1 = 1 := by
    rw [three_mul h, hST, hUV, one_mul, three_one h]
  have hmid := transport _ _ _ _ _ hMN hNM (unscale h A B Y Z p q S T U V hTS hVU hT hV)
    (flip_sq h) hflip
  have hj := exchange_sq h p q hqp
  obtain ⟨hk, hkd⟩ := transport _ _ _ _ _ hj hj
    (exchange_intertwine h (A * Y) B Y Z p q hqp hBp hqB hYp hqY) hmid.1 hmid.2
  intro J k y
  have hy : y * y = 1 := by
    unfold y
    rw [diag_mul h, flip_sq h, one_mul, diag_one h]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc y k k, hk, mul_one, hy]
  · rw [← mul_assoc, mul_assoc k y y, hy, mul_one, hk]
  · have hy' : (three u v (B * Y) (-(A * Y)) 0 - 1) * y =
        y * (-three u v (A * Y) (-(B * Y)) 0 - 1) := by
      unfold y
      rw [mul_sub, inner_flip_neg h, mul_one, sub_mul, one_mul]
    rw [← mul_assoc _ y k, hy', mul_assoc y k, hkd, mul_assoc y (_ - 1)]

end Algebra
end Trade

open Trade

/-- Construct the two endpoints of the interpolation. The error is controlled
by the distance of the companion operators, independently of the size of the
similarities. -/
theorem trade {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ Module.Finite ℂ H) (A B p q S T U V : H →L[ℂ] H)
    (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)) (d L : ℝ)
    (hA : ‖A‖ ≤ 3) (hB : ‖B‖ ≤ 3) (hd : ‖A - B‖ ≤ d)
    (hqp : q * p = 1) (hBp : B * p = p) (hqB : q * B = q)
    (hφ : ∀ X, φ X * p = p * X ∧ q * φ X = X * q)
    (hST : S * T = 1) (hTS : T * S = 1) (hUV : U * V = 1) (hVU : V * U = 1)
    (hP : ‖S * A * T‖ ≤ 1 / 8) (hQ : ‖U * (B - p * q) * V‖ ≤ 1 / 8)
    (hcomm : ∀ X, Commute T (φ X) ∧ Commute V (φ X))
    (hL : 1 ≤ L) (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L)
    (hS : ‖S‖ ≤ L) (hT : ‖T‖ ≤ L) (hU : ‖U‖ ≤ L) (hV : ‖V‖ ≤ L) :
    ∃ A₀ B₀ F G : H →L[ℂ] H, F * G = 1 ∧ G * F = 1 ∧ B₀ * F = F * A₀ ∧
      ‖A₀ - B₀ - 1‖ ≤ 4 * d ∧ ‖A₀‖ ≤ 13 ∧ ‖B₀‖ ≤ 13 ∧
      ‖F‖ ≤ 1000 * L ^ 6 ∧ ‖G‖ ≤ 1000 * L ^ 6 := by
  obtain ⟨u, v, h⟩ := exists_cuntzPair_of_not_module_finite hH
  obtain ⟨hu, hv⟩ := norms h
  obtain ⟨Z, hZ, hz⟩ := fixed u v _ _ φ hu hv hP hQ
  obtain ⟨hfg, hgf, hsim⟩ := Trade.algebra h A B (φ Z) Z p q S T U V hqp hBp hqB
    (hφ Z).1 (hφ Z).2 hST hTS hUV hVU (hcomm Z).1 (hcomm Z).2 hz
  obtain ⟨he, ha, hb⟩ := endpoint_norms h A B (φ Z) d hA hB hd
    ((NonUnitalStarAlgHom.norm_apply_le φ Z).trans hZ)
  exact ⟨_, _, _, _, hfg, hgf, hsim, he, ha, hb,
    sim_norms h p q S T U V L hL hp hq hS hT hU hV (flip_sq h)⟩

end Commutators
