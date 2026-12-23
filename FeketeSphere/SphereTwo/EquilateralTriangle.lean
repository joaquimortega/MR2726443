/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Sphere.Geodesic

/-!
# The equilateral triangle of `𝕊²` (M13)

The angle `A` and the circumradius `R` of the equilateral spherical triangle of side `δ`
(`IsEquilateral`), and the facts about it that are used for the area of a Voronoi cell:

* `IsEquilateral.sq_le`: the spherical excess `3A - π` is at least `(√3/4) δ²`;
* `IsEquilateral.not_three`: three points of a closed disc of radius `R`, two of them in the open
  disc, are not at mutual distances at least `δ`;
* `IsEquilateral.integral_segment_le`: the estimate of the area cut from a disc of radius `R` by one
  bisector.

Reference: J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*,
Constr. Approx. 32 (2010), 513–521 (the local estimate of pp. 520–521).
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace FeketeSphere

/-! ### Elementary facts -/

/-- `arcsin (1/2) = π/6`. -/
theorem arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  have := Real.pi_pos
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]

/-- `cos x > 1/2` for `0 ≤ x < π/3`. -/
theorem one_half_lt_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 3) : 1 / 2 < Real.cos x := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1

/-- Among three unit vectors two have inner product at least `-1/2`. -/
theorem neg_half_le_inner_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    -(1 / 2) ≤ inner ℝ x y ∨ -(1 / 2) ≤ inner ℝ x z ∨ -(1 / 2) ≤ inner ℝ y z := by
  have h : 0 ≤ ‖x + y + z‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hx, hy, hz] at h
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  linarith

/-! ### The angle and the circumradius -/

/-- `A` is the angle and `R` the circumradius of the equilateral spherical triangle of side `δ`. -/
structure IsEquilateral (δ A R : ℝ) : Prop where
  /-- The side is between `0` and `2π/3`. -/
  side_mem : δ ∈ Ioo 0 (2 * Real.pi / 3)
  /-- The angle is between `π/3` and `π`. -/
  angle_mem : A ∈ Ioo (Real.pi / 3) Real.pi
  /-- The circumradius is between `0` and `π/2`. -/
  radius_mem : R ∈ Ioo 0 (Real.pi / 2)
  /-- The right triangle with hypotenuse `R`, leg `δ/2`, angles `A/2` and `π/3`. -/
  cos_mul_sin : Real.cos (δ / 2) * Real.sin (A / 2) = 1 / 2
  /-- The angle `A/2` in the same triangle. -/
  tan_mul_cos : Real.tan R * Real.cos (A / 2) = Real.tan (δ / 2)
  /-- The side in terms of the circumradius. -/
  cos_side : Real.cos δ = Real.cos R ^ 2 - Real.sin R ^ 2 / 2

/-- For `0 < δ < 2π/3` there is an equilateral spherical triangle of side `δ`. -/
theorem exists_isEquilateral {δ : ℝ} (hδ : δ ∈ Ioo 0 (2 * Real.pi / 3)) :
    ∃ A R, IsEquilateral δ A R := by
  obtain ⟨h0, h1⟩ := hδ
  have : 0 < Real.pi := Real.pi_pos
  set c := Real.cos (δ / 2) with hc
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := δ / 2) le_rfl (by linarith)
      (by linarith)
    rwa [Real.cos_zero] at this
  have hc2 : 1 / 2 < c := one_half_lt_cos (by linarith) (by linarith)
  have : 0 < c := by linarith
  set y := 1 / (2 * c) with hy
  have hy1 : 1 / 2 < y := by
    rw [hy, lt_div_iff₀ (by positivity)]
    linarith
  have hy2 : y < 1 := by
    rw [hy, div_lt_one (by positivity)]
    linarith
  have hlo : Real.pi / 6 < Real.arcsin y := by
    rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, hy2.le⟩,
      Real.sin_pi_div_six]
    exact hy1
  have hhi : Real.arcsin y < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hy2
  have hsin : Real.sin (Real.arcsin y) = y := Real.sin_arcsin (by linarith) hy2.le
  have hcosa : 0 < Real.cos (Real.arcsin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have htan : 0 < Real.tan (δ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  set T := Real.tan (δ / 2) / Real.cos (Real.arcsin y) with hT
  have hT0 : 0 < T := div_pos htan hcosa
  have ha : 2 * Real.arcsin y / 2 = Real.arcsin y := by ring
  refine ⟨2 * Real.arcsin y, Real.arctan T, ⟨h0, h1⟩, ⟨by linarith, by linarith⟩,
    ⟨Real.arctan_pos.2 hT0, Real.arctan_lt_pi_div_two T⟩, ?_, ?_, ?_⟩
  · rw [ha, hsin, ← hc, hy]
    field_simp
  · rw [ha, Real.tan_arctan, hT, div_mul_cancel₀ _ hcosa.ne']
  · have hcos2 : Real.cos δ = 2 * c ^ 2 - 1 := by
      rw [hc, ← Real.cos_two_mul]
      ring_nf
    have h4 : 0 < 4 * c ^ 2 - 1 := by nlinarith
    have hca : Real.cos (Real.arcsin y) ^ 2 = (4 * c ^ 2 - 1) / (4 * c ^ 2) := by
      rw [Real.cos_sq', hsin, hy]
      field_simp
      ring
    have htd : Real.tan (δ / 2) ^ 2 = (1 - c ^ 2) / c ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq, ← hc]
    have hT2 : 1 + T ^ 2 = 3 / (4 * c ^ 2 - 1) := by
      have : T ^ 2 = 4 * (1 - c ^ 2) / (4 * c ^ 2 - 1) := by
        rw [hT, div_pow, hca, htd]
        field_simp
      rw [this, eq_div_iff h4.ne', add_mul, div_mul_cancel₀ _ h4.ne']
      ring
    have hR : Real.cos (Real.arctan T) ^ 2 = (4 * c ^ 2 - 1) / 3 := by
      rw [Real.cos_sq_arctan, hT2, one_div_div]
    rw [hcos2, Real.sin_sq, hR]
    ring

/-- The circumradius is less than the side. -/
theorem IsEquilateral.radius_lt {δ A R : ℝ} (h : IsEquilateral δ A R) : R < δ := by
  obtain ⟨hR0, hR1⟩ := h.radius_mem
  obtain ⟨h0, h1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  have hs : 0 < Real.sin R := Real.sin_pos_of_pos_of_lt_pi hR0 (by linarith)
  have hc : 0 ≤ Real.cos R := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hR1.le⟩
  have hlt : Real.cos δ < Real.cos R := by
    rw [h.cos_side]
    nlinarith [Real.cos_le_one R, pow_pos hs 2]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨h0.le, by linarith⟩ ⟨hR0.le, by linarith⟩).1 hlt

/-- The angle of the equilateral triangle as a function of its side. -/
private theorem IsEquilateral.angle_eq {δ A R : ℝ} (h : IsEquilateral δ A R) :
    A = 2 * Real.arcsin (1 / (2 * Real.cos (δ / 2))) := by
  obtain ⟨hA0, hA1⟩ := h.angle_mem
  have : 0 < Real.pi := Real.pi_pos
  have hc : Real.cos (δ / 2) ≠ 0 := by
    intro h0
    have := h.cos_mul_sin
    rw [h0, zero_mul] at this
    norm_num at this
  have hs : Real.sin (A / 2) = 1 / (2 * Real.cos (δ / 2)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hc)]
    linear_combination 2 * h.cos_mul_sin
  rw [← hs, Real.arcsin_sin (by linarith) (by linarith)]
  ring

/-! ### The spherical excess -/

/-- The spherical excess `3A - π` of the equilateral triangle as a function of its half side. -/
def triangleExcess (x : ℝ) : ℝ := 6 * Real.arcsin (1 / (2 * Real.cos x)) - Real.pi

/-- The degenerate triangle has no excess. -/
theorem triangleExcess_zero : triangleExcess 0 = 0 := by
  rw [triangleExcess, Real.cos_zero, mul_one, arcsin_one_half]
  ring

/-- The derivative of the spherical excess with respect to the half side. -/
theorem hasDerivAt_triangleExcess {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 3) :
    HasDerivAt triangleExcess (6 * Real.tan x / √(4 * Real.cos x ^ 2 - 1)) x := by
  have hc := one_half_lt_cos h0 h1
  have : 0 < Real.cos x := by linarith
  have hy0 : 0 < 1 / (2 * Real.cos x) := by positivity
  have hy1 : 1 / (2 * Real.cos x) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hD : 0 < 4 * Real.cos x ^ 2 - 1 := by nlinarith
  have hsq : √(1 - (1 / (2 * Real.cos x)) ^ 2) =
      √(4 * Real.cos x ^ 2 - 1) / (2 * Real.cos x) := by
    rw [show 1 - (1 / (2 * Real.cos x)) ^ 2 = (4 * Real.cos x ^ 2 - 1) / (2 * Real.cos x) ^ 2 by
      field_simp; ring, Real.sqrt_div hD.le, Real.sqrt_sq (by positivity)]
  have h2 : HasDerivAt (fun x ↦ 1 / (2 * Real.cos x))
      (Real.sin x / (2 * Real.cos x ^ 2)) x := by
    simp only [one_div]
    refine (((Real.hasDerivAt_cos x).const_mul 2).inv (by positivity)).congr_deriv ?_
    field_simp
  have h3 := (((Real.hasDerivAt_arcsin (by linarith) hy1.ne).comp x h2).const_mul 6).sub_const
    Real.pi
  refine h3.congr_deriv ?_
  have : √(4 * Real.cos x ^ 2 - 1) ≠ 0 := by positivity
  rw [hsq, Real.tan_eq_sin_div_cos]
  field_simp

/-- The spherical excess of the triangle of side `δ` is `triangleExcess (δ/2)`. -/
theorem IsEquilateral.three_mul_angle_sub_pi {δ A R : ℝ} (h : IsEquilateral δ A R) :
    3 * A - Real.pi = triangleExcess (δ / 2) := by
  rw [triangleExcess, h.angle_eq]
  ring

/-- The spherical excess `3A - π`, which is the area of the triangle, is at least the area
`(√3/4) δ²` of the plane equilateral triangle. -/
theorem IsEquilateral.sq_le {δ A R : ℝ} (h : IsEquilateral δ A R) :
    √3 / 4 * δ ^ 2 ≤ 3 * A - Real.pi := by
  obtain ⟨h0, h1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  set f : ℝ → ℝ := fun x ↦ triangleExcess (x / 2) - √3 / 4 * x ^ 2 with hf
  have hd : ∀ x ∈ Ico 0 (2 * Real.pi / 3), HasDerivAt f
      (3 * Real.tan (x / 2) / √(4 * Real.cos (x / 2) ^ 2 - 1) - √3 / 2 * x) x := by
    intro x hx
    have h2 := (hasDerivAt_triangleExcess (x := x / 2) (by linarith [hx.1])
      (by linarith [hx.2])).comp x ((hasDerivAt_id x).div_const 2)
    refine (h2.sub (((hasDerivAt_id x).pow 2).const_mul (√3 / 4))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    ring
  have hmono : MonotoneOn f (Ico 0 (2 * Real.pi / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hc : 1 / 2 < Real.cos (x / 2) :=
      one_half_lt_cos (by linarith [hx.1]) (by linarith [hx.2])
    have htan : x / 2 ≤ Real.tan (x / 2) :=
      Real.le_tan (by linarith [hx.1]) (by linarith [hx.2])
    have h3 : √(4 * Real.cos (x / 2) ^ 2 - 1) ≤ √3 :=
      Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one (x / 2)])
    have h4 : 0 < √(4 * Real.cos (x / 2) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [sub_nonneg, le_div_iff₀ h4]
    calc √3 / 2 * x * √(4 * Real.cos (x / 2) ^ 2 - 1)
        ≤ √3 / 2 * x * √3 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) hx.1.le)
      _ = 3 * (x / 2) := by linear_combination (x / 2) * h33
      _ ≤ 3 * Real.tan (x / 2) := by linarith
  have hf0 : f 0 = 0 := by
    simp only [hf, zero_div, triangleExcess_zero]
    ring
  have := hmono (left_mem_Ico.2 (by positivity)) ⟨h0.le, h1⟩ h0.le
  rw [hf0, hf] at this
  have h2 := h.three_mul_angle_sub_pi
  linarith

/-! ### Three points of a disc of radius `R` -/

/-- The cosine of the side is less than the cosine of the distance of two points at distances
`a < R` and `b ≤ R` from the centre, seen from it under an angle of cosine at least `-1/2`. -/
private theorem cos_side_lt {R a b c : ℝ} (hR' : R < Real.pi / 2) (ha : 0 ≤ a)
    (haR : a < R) (hb : 0 ≤ b) (hbR : b ≤ R) (hc : -(1 / 2) ≤ c) :
    Real.cos R ^ 2 - Real.sin R ^ 2 / 2 <
      Real.cos a * Real.cos b + Real.sin a * Real.sin b * c := by
  have h1 : Real.cos R < Real.cos a := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ha hR'.le haR
  have h2 : Real.cos R ≤ Real.cos b := Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith) hbR
  have h3 : Real.sin a ≤ Real.sin R :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hR'.le haR.le
  have h4 : Real.sin b ≤ Real.sin R :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hR'.le hbR
  have h5 := Real.cos_pos_of_mem_Ioo (x := R) ⟨by linarith, hR'⟩
  have h6 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have h7 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have h8 := mul_nonneg h6 h7
  nlinarith [mul_le_mul h3 h4 h7 (h6.trans h3), mul_lt_mul h1 h2 h5 (h5.trans h1).le]

/-- If `v`, `w`, `w'` are at distance at most `R` from `u`, `w` and `w'` at distance less than `R`,
and `v` is at distance at least `δ` from `w` and from `w'`, then `d(w, w') < δ`. -/
theorem IsEquilateral.not_three {δ A R : ℝ} (h : IsEquilateral δ A R) {u v w w' : Sph 2}
    (hv : geoDist u v ≤ R) (hw : geoDist u w < R) (hw' : geoDist u w' < R) (h₁ : δ ≤ geoDist v w)
    (h₂ : δ ≤ geoDist v w') : geoDist w w' < δ := by
  obtain ⟨hR0, hR1⟩ := h.radius_mem
  obtain ⟨hδ0, hδ1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  have lt_side : ∀ x y : Sph 2, Real.cos δ <
      inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) →
      geoDist x y < δ := by
    intro x y hxy
    rw [← cos_geoDist] at hxy
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hδ0.le, by linarith⟩
      ⟨geoDist_nonneg x y, geoDist_le_pi x y⟩).1 hxy
  obtain ⟨p, hp, hvp⟩ := exists_isONPair one_le_two u v
  obtain ⟨q, hq, hwq⟩ := exists_isONPair one_le_two u w
  obtain ⟨q', hq', hwq'⟩ := exists_isONPair one_le_two u w'
  have key : ∀ (x y : Sph 2) (s s' : EuclideanSpace ℝ (Fin 3)),
      IsONPair (u : EuclideanSpace ℝ (Fin 3)) s → IsONPair (u : EuclideanSpace ℝ (Fin 3)) s' →
      (x : EuclideanSpace ℝ (Fin 3)) = Real.cos (geoDist u x) • (u : EuclideanSpace ℝ (Fin 3)) +
        Real.sin (geoDist u x) • s →
      (y : EuclideanSpace ℝ (Fin 3)) = Real.cos (geoDist u y) • (u : EuclideanSpace ℝ (Fin 3)) +
        Real.sin (geoDist u y) • s' →
      geoDist u x < R → geoDist u y ≤ R → -(1 / 2) ≤ inner ℝ s s' → geoDist x y < δ := by
    intro x y s s' hs hs' hx hy hxR hyR hss
    refine lt_side x y ?_
    have huu : inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have hsu : inner ℝ s (u : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [real_inner_comm]
      exact hs.inner_eq_zero
    have hin : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) =
        Real.cos (geoDist u x) * Real.cos (geoDist u y) +
          Real.sin (geoDist u x) * Real.sin (geoDist u y) * inner ℝ s s' := by
      rw [hx, hy]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huu, hsu, hs'.inner_eq_zero]
      ring
    rw [hin, h.cos_side]
    exact cos_side_lt hR1 (geoDist_nonneg u x) hxR (geoDist_nonneg u y) hyR hss
  have hsum := neg_half_le_inner_of_norm_eq_one hp.norm_right hq.norm_right hq'.norm_right
  rcases hsum with hs | hs | hs
  · have := key w v q p hq hp hwq hvp hw hv (by rwa [real_inner_comm])
    rw [geoDist_comm] at this
    exact absurd h₁ (not_le.2 this)
  · have := key w' v q' p hq' hp hwq' hvp hw' hv (by rwa [real_inner_comm])
    rw [geoDist_comm] at this
    exact absurd h₂ (not_le.2 this)
  · exact key w w' q q' hq hq' hwq hwq' hw hw'.le hs

/-! ### The area cut by a bisector -/

/-- The monotonicity of `ψ ↦ cos (ψ x) / cos ψ`, without derivatives. -/
private theorem cos_mul_cos_le {a ψ x : ℝ} (hψ : 0 ≤ ψ) (hψa : ψ ≤ a) (ha : a ≤ Real.pi / 2)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.cos a * Real.cos (ψ * x) ≤ Real.cos ψ * Real.cos (a * x) := by
  have key : ∀ y ∈ Icc (-1 : ℝ) 1, Real.cos (a + ψ * y) ≤ Real.cos (ψ + a * y) := by
    intro y hy
    have h1 : 0 ≤ (a - ψ) * (1 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
    have h2 : 0 ≤ (a + ψ) * (1 + y) := mul_nonneg (by linarith) (by linarith [hy.1])
    have h3 : ψ * y ≤ ψ := mul_le_of_le_one_right hψ hy.2
    rw [← Real.cos_abs (ψ + a * y)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 := key x hx
  have h2 := key (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [mul_neg, ← sub_eq_add_neg] at h2
  rw [Real.cos_add, Real.cos_add] at h1
  rw [Real.cos_sub, Real.cos_sub] at h2
  linarith

/-- The integrand of the area of a segment is continuous on the arc. -/
private theorem intervalIntegrable_segment (T : ℝ) {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ < Real.pi / 2) :
    IntervalIntegrable (fun φ ↦ Real.cos (Real.arctan (T / Real.cos φ))) volume (-ψ) ψ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith)]
  refine Real.continuous_cos.comp_continuousOn (Real.continuous_arctan.comp_continuousOn
    (continuousOn_const.div Real.continuousOn_cos fun φ hφ ↦ ?_))
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).ne'

/-- The extreme case `t = δ/2`: the integral is `π/3`. -/
private theorem IsEquilateral.integral_half_side {δ A R : ℝ} (h : IsEquilateral δ A R) :
    ∫ φ in (-(A / 2))..(A / 2), Real.cos (Real.arctan (Real.tan (δ / 2) / Real.cos φ)) =
      Real.pi / 3 := by
  obtain ⟨hA0, hA1⟩ := h.angle_mem
  obtain ⟨h0, h1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  set c := Real.cos (δ / 2) with hc
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hder : ∀ φ ∈ uIcc (-(A / 2)) (A / 2), HasDerivAt (fun φ ↦ Real.arcsin (c * Real.sin φ))
      (Real.cos (Real.arctan (Real.tan (δ / 2) / Real.cos φ))) φ := by
    intro φ hφ
    rw [uIcc_of_le (by linarith)] at hφ
    have hcφ : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hs : (c * Real.sin φ) ^ 2 < 1 := by
      have : Real.sin φ ^ 2 < 1 := by
        rw [Real.sin_sq]
        nlinarith
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.sin φ), pow_le_one₀ (n := 2) hc0.le hc1]
    have hs' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hs)
    have hd := (Real.hasDerivAt_arcsin hs'.1.ne' hs'.2.ne).comp φ
      ((Real.hasDerivAt_sin φ).const_mul c)
    refine hd.congr_deriv ?_
    have h1s : 0 < 1 - (c * Real.sin φ) ^ 2 := by linarith
    have ht : 1 + (Real.tan (δ / 2) / Real.cos φ) ^ 2 =
        (1 - (c * Real.sin φ) ^ 2) / (c * Real.cos φ) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, ← hc, div_div, div_pow, Real.sin_sq, ← hc]
      simp only [mul_pow]
      rw [Real.sin_sq φ]
      field_simp
      ring
    rw [Real.cos_arctan, ht, Real.sqrt_div h1s.le, Real.sqrt_sq (by positivity), one_div_div]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (intervalIntegrable_segment _ (by linarith) (by linarith)), Real.sin_neg, mul_neg,
    Real.arcsin_neg, hc, h.cos_mul_sin, arcsin_one_half]
  ring

/-- On the arc `cos φ ≥ cos ψ` that is cut by a bisector, the point of the bisector
`tan θ cos φ = T` is at distance `θ ≤ R` from the centre, where `T = tan R cos ψ`. -/
theorem cos_le_cos_arctan {R T ψ φ : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2))
    (hT : Real.tan R * Real.cos ψ = T) (hT0 : 0 ≤ T) (hc : 0 < Real.cos φ)
    (h : Real.cos ψ ≤ Real.cos φ) : Real.cos R ≤ Real.cos (Real.arctan (T / Real.cos φ)) := by
  have htan : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR.1 hR.2
  have h1 : T / Real.cos φ ≤ Real.tan R := by
    rw [div_le_iff₀ hc, ← hT]
    exact mul_le_mul_of_nonneg_left h htan.le
  have h2 : Real.arctan (T / Real.cos φ) ≤ R := by
    have := Real.arctan_strictMono.monotone h1
    rwa [Real.arctan_tan (by linarith [hR.1, Real.pi_pos]) hR.2] at this
  exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2 (div_nonneg hT0 hc.le))
    (by linarith [hR.2, Real.pi_pos]) h2

/-- The mean `π/(3A)` of `integral_segment_le` for `t = δ/2` is at least `cos R`: the area that is
cut is not negative. -/
theorem IsEquilateral.cos_radius_le {δ A R : ℝ} (h : IsEquilateral δ A R) :
    Real.cos R ≤ Real.pi / (3 * A) := by
  obtain ⟨hA0, hA1⟩ := h.angle_mem
  obtain ⟨h0, h1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  have htan : 0 ≤ Real.tan (δ / 2) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have hle : ∫ _ in (-(A / 2))..(A / 2), Real.cos R ≤
      ∫ φ in (-(A / 2))..(A / 2), Real.cos (Real.arctan (Real.tan (δ / 2) / Real.cos φ)) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_segment _ (by linarith) (by linarith)) fun φ hφ ↦ ?_
    refine cos_le_cos_arctan h.radius_mem h.tan_mul_cos htan
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) ?_
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨hφ.1, hφ.2⟩)
  rw [h.integral_half_side, intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The area of the part of the cap `B(v, R)` cut by the bisector of `v` and a point at distance
`2t`, for `δ/2 ≤ t < R`, is at most the fraction `ψ/(A/2)` of the area cut when `t = δ/2`, where
`ψ`, `cos ψ = tan t / tan R`, is half the angle of the arc that is cut. -/
theorem IsEquilateral.integral_segment_le {δ A R : ℝ} (h : IsEquilateral δ A R) {t ψ : ℝ}
    (ht : δ / 2 ≤ t) (htR : t < R) (hψ : ψ ∈ Ioo 0 (Real.pi / 2))
    (hcos : Real.tan R * Real.cos ψ = Real.tan t) :
    ∫ φ in (-ψ)..ψ, (Real.cos (Real.arctan (Real.tan t / Real.cos φ)) - Real.cos R) ≤
      2 * ψ * (Real.pi / (3 * A) - Real.cos R) := by
  obtain ⟨hA0, hA1⟩ := h.angle_mem
  obtain ⟨h0, -⟩ := h.side_mem
  obtain ⟨hR0, hR1⟩ := h.radius_mem
  obtain ⟨hψ0, hψ1⟩ := hψ
  have : 0 < Real.pi := Real.pi_pos
  set a := A / 2 with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < Real.pi / 2 := by linarith
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR0 hR1
  have htd : 0 < Real.tan (δ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have htt : Real.tan (δ / 2) ≤ Real.tan t :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht
  have hψa : ψ ≤ a := by
    have : Real.cos a ≤ Real.cos ψ :=
      le_of_mul_le_mul_left (by rw [h.tan_mul_cos, hcos]; exact htt) htanR
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨ha0.le, by linarith⟩ ⟨hψ0.le, by linarith⟩).1 this
  set F : ℝ → ℝ := fun φ ↦ Real.cos (Real.arctan (Real.tan t / Real.cos φ))
  set G : ℝ → ℝ := fun φ ↦ Real.cos (Real.arctan (Real.tan (δ / 2) / Real.cos φ))
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, F (ψ * x) ≤ G (a * x) := by
    intro x hx
    have hbound : ∀ b : ℝ, 0 ≤ b → b < Real.pi / 2 → 0 < Real.cos (b * x) := by
      intro b hb0 hb1
      have h1 : b * x ≤ b := mul_le_of_le_one_right hb0 hx.2
      have h2 : b * (-1) ≤ b * x := mul_le_mul_of_nonneg_left hx.1 hb0
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcψ := hbound ψ hψ0.le hψ1
    have hca := hbound a ha0.le ha1
    have hle : Real.tan (δ / 2) / Real.cos (a * x) ≤ Real.tan t / Real.cos (ψ * x) := by
      rw [div_le_div_iff₀ hca hcψ, ← hcos, ← h.tan_mul_cos, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (cos_mul_cos_le hψ0.le hψa ha1.le hx) htanR.le
    exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2 (div_nonneg htd.le hca.le))
      (by linarith [Real.arctan_lt_pi_div_two (Real.tan t / Real.cos (ψ * x))])
      (Real.arctan_strictMono.monotone hle)
  have hFi : IntervalIntegrable F volume (-ψ) ψ := intervalIntegrable_segment _ hψ0.le hψ1
  have hGi : IntervalIntegrable G volume (-a) a := intervalIntegrable_segment _ ha0.le ha1
  have hFi' : IntervalIntegrable (fun x ↦ F (ψ * x)) volume (-1) 1 := by
    have := hFi.comp_mul_left (c := ψ)
    rwa [neg_div, div_self hψ0.ne'] at this
  have hGi' : IntervalIntegrable (fun x ↦ G (a * x)) volume (-1) 1 := by
    have := hGi.comp_mul_left (c := a)
    rwa [neg_div, div_self ha0.ne'] at this
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hFi' hGi' hpt
  have hFs := intervalIntegral.mul_integral_comp_mul_left (f := F) (a := -1) (b := 1) ψ
  have hGs := intervalIntegral.mul_integral_comp_mul_left (f := G) (a := -1) (b := 1) a
  rw [mul_neg_one, mul_one] at hFs hGs
  have hGv : ∫ φ in (-a)..a, G φ = Real.pi / 3 := h.integral_half_side
  have hfin : ∫ φ in (-ψ)..ψ, F φ ≤ ψ * (Real.pi / 3 / a) := by
    rw [← hFs]
    refine mul_le_mul_of_nonneg_left (hmono.trans_eq ?_) hψ0.le
    rw [eq_div_iff ha0.ne', mul_comm, hGs, hGv]
  have hA : ψ * (Real.pi / 3 / a) = 2 * ψ * (Real.pi / (3 * A)) := by
    have : A ≠ 0 := by linarith
    rw [ha]
    field_simp
  change ∫ φ in (-ψ)..ψ, (F φ - Real.cos R) ≤ _
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

end FeketeSphere
