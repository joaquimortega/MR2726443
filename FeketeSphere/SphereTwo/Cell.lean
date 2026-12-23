/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.SphereTwo.Coordinates

/-!
# Voronoi cells of separated points of `𝕊²` (M13)

Let the points `v, w_1, w_2, …` of `𝕊²` be at mutual distances at least `δ`. The part of the Voronoi
cell of `v` at distance less than `R` from `v`, where `R` is the circumradius of the equilateral
triangle of side `δ`, has area at least `2π(1 - π/(3A))`, where `A` is the angle of that triangle
(`le_surface_cell`). This gives Fejes Tóth's bound, and it replaces in the local estimate of the
paper the inequality of Molnár.

## Implementation notes

* SIMPLIFICATION. The slice of the cell at the longitude `x` is taken to be
  `θ < arccos (cos R + ∑_w k_w x)`, where `k_w x` is the area cut by the point `w` (zero off its
  arc). This set is contained in the cell without knowing that the arcs are disjoint; disjointness
  (`not_three`) is only used to bound the sum of the lengths of the arcs by `2π`.
* SIMPLIFICATION. The monotonicity of `ψ ↦ cos (ψ x) / cos ψ` is proved with the addition formulas
  instead of a derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace FeketeSphere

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

theorem exists_isEquilateral {δ : ℝ} (hδ : δ ∈ Ioo 0 (2 * Real.pi / 3)) :
    ∃ A R, IsEquilateral δ A R := by
  obtain ⟨h0, h1⟩ := hδ
  have : 0 < Real.pi := Real.pi_pos
  set c := Real.cos (δ / 2) with hc
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := δ / 2) le_rfl (by linarith)
      (by linarith)
    rwa [Real.cos_zero] at this
  have hc2 : 1 / 2 < c := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := δ / 2) (y := Real.pi / 3) (by linarith)
      (by linarith) (by linarith)
    rwa [Real.cos_pi_div_three] at this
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

/-- The spherical excess `3A - π`, which is the area of the triangle, is at least the area
`(√3/4) δ²` of the plane equilateral triangle. -/
theorem IsEquilateral.sq_le {δ A R : ℝ} (h : IsEquilateral δ A R) :
    √3 / 4 * δ ^ 2 ≤ 3 * A - Real.pi := by
  obtain ⟨h0, h1⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  set f : ℝ → ℝ := fun x ↦
    3 * (2 * Real.arcsin (1 / (2 * Real.cos (x / 2)))) - Real.pi - √3 / 4 * x ^ 2 with hf
  have hcos : ∀ x ∈ Ico 0 (2 * Real.pi / 3), 1 / 2 < Real.cos (x / 2) := by
    intro x hx
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := x / 2) (y := Real.pi / 3)
      (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
    rwa [Real.cos_pi_div_three] at this
  have harg : ∀ x ∈ Ico 0 (2 * Real.pi / 3), 1 / (2 * Real.cos (x / 2)) < 1 := by
    intro x hx
    have := hcos x hx
    rw [div_lt_one (by linarith)]
    linarith
  have hpos : ∀ x ∈ Ico 0 (2 * Real.pi / 3), 0 < 1 / (2 * Real.cos (x / 2)) := by
    intro x hx
    have := hcos x hx
    exact div_pos one_pos (by linarith)
  have hcont : ContinuousOn f (Ico 0 (2 * Real.pi / 3)) := by
    have : ContinuousOn (fun x : ℝ ↦ 1 / (2 * Real.cos (x / 2))) (Ico 0 (2 * Real.pi / 3)) :=
      continuousOn_const.div (by fun_prop) fun x hx ↦ by linarith [hcos x hx]
    exact (((Real.continuous_arcsin.comp_continuousOn this).const_smul (2 : ℝ)).const_smul
      (3 : ℝ) |>.sub continuousOn_const).sub (by fun_prop)
  have hmono : MonotoneOn f (Ico 0 (2 * Real.pi / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) hcont
      (f' := fun x ↦ 3 * Real.tan (x / 2) / √(4 * Real.cos (x / 2) ^ 2 - 1) - √3 / 2 * x)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    all_goals
      rw [interior_Ico] at hx
      have hx' : x ∈ Ico 0 (2 * Real.pi / 3) := Ioo_subset_Ico_self hx
      have hc := hcos x hx'
      have : 0 < Real.cos (x / 2) := by linarith
      have h4 : 0 < 4 * Real.cos (x / 2) ^ 2 - 1 := by nlinarith
    · have hu : HasDerivAt (fun x : ℝ ↦ 1 / (2 * Real.cos (x / 2)))
          (Real.sin (x / 2) / (4 * Real.cos (x / 2) ^ 2)) x := by
        have := ((((hasDerivAt_id x).div_const 2).cos).const_mul 2).inv
          (by positivity : (2 : ℝ) * Real.cos (x / 2) ≠ 0)
        simp only [id_eq] at this
        simp only [one_div]
        refine this.congr_deriv ?_
        field_simp
        ring
      have hsq : √(1 - (1 / (2 * Real.cos (x / 2))) ^ 2) =
          √(4 * Real.cos (x / 2) ^ 2 - 1) / (2 * Real.cos (x / 2)) := by
        rw [show 1 - (1 / (2 * Real.cos (x / 2))) ^ 2 =
          (4 * Real.cos (x / 2) ^ 2 - 1) / (2 * Real.cos (x / 2)) ^ 2 by field_simp; ring,
          Real.sqrt_div h4.le, Real.sqrt_sq (by positivity)]
      have ha := (Real.hasDerivAt_arcsin (by linarith [hpos x hx']) (harg x hx').ne).comp x hu
      have hd := (((ha.const_mul 2).const_mul 3).sub_const Real.pi).sub
        (((hasDerivAt_id x).pow 2).const_mul (√3 / 4))
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      have : 0 < √(4 * Real.cos (x / 2) ^ 2 - 1) := Real.sqrt_pos.2 h4
      rw [hsq, Real.tan_eq_sin_div_cos]
      simp only [id_eq, Nat.cast_ofNat]
      field_simp
      ring
    · have htan : x / 2 ≤ Real.tan (x / 2) :=
        Real.le_tan (by linarith [hx.1]) (by linarith [hx.2])
      have h3 : √(4 * Real.cos (x / 2) ^ 2 - 1) ≤ √3 :=
        Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one (x / 2)])
      have h4' : 0 < √(4 * Real.cos (x / 2) ^ 2 - 1) := Real.sqrt_pos.2 h4
      have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [sub_nonneg, le_div_iff₀ h4']
      calc √3 / 2 * x * √(4 * Real.cos (x / 2) ^ 2 - 1)
          ≤ √3 / 2 * x * √3 :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) hx.1.le)
        _ = 3 * (x / 2) := by linear_combination (x / 2) * h33
        _ ≤ 3 * Real.tan (x / 2) := by linarith
  have hf0 : f 0 = 0 := by
    have : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
    simp only [hf, zero_div, Real.cos_zero, mul_one, this]
    ring
  have := hmono (left_mem_Ico.2 (by positivity)) ⟨h0.le, h1⟩ h0.le
  rw [hf0, hf] at this
  simp only [← h.angle_eq] at this
  linarith

/-- The cosine of the side is less than the cosine of the distance of two points at distances
`a < R` and `b ≤ R` from the centre, seen from it under an angle of cosine at least `-1/2`. -/
private theorem cos_side_lt {R a b c : ℝ} (hR : 0 < R) (hR' : R < Real.pi / 2) (ha : 0 ≤ a)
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

/-- Three points at distance at most `R` from `u`, one of them at distance less than `R`, are not at
mutual distances at least `δ`. -/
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
    exact cos_side_lt hR0 hR1 (geoDist_nonneg u x) hxR (geoDist_nonneg u y) hyR hss
  have hsum : -(1 / 2) ≤ inner ℝ p q ∨ -(1 / 2) ≤ inner ℝ p q' ∨ -(1 / 2) ≤ inner ℝ q q' := by
    have h3 : 0 ≤ ‖p + q + q'‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
      hp.norm_right, hq.norm_right, hq'.norm_right] at h3
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    linarith
  rcases hsum with hs | hs | hs
  · have := key w v q p hq hp hwq hvp hw hv (by rwa [real_inner_comm])
    rw [geoDist_comm] at this
    exact absurd h₁ (not_le.2 this)
  · have := key w' v q' p hq' hp hwq' hvp hw' hv (by rwa [real_inner_comm])
    rw [geoDist_comm] at this
    exact absurd h₂ (not_le.2 this)
  · exact key w w' q q' hq hq' hwq hwq' hw hw'.le hs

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
    Real.arcsin_neg, hc, h.cos_mul_sin, ← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith) (by linarith)]
  ring

/-- On the arc that is cut the point of the bisector is at distance at most `R`. -/
private theorem cos_le_cos_arctan {R T ψ φ : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2))
    (hT : Real.tan R * Real.cos ψ = T) (hT0 : 0 ≤ T) (hc : 0 < Real.cos φ)
    (h : Real.cos ψ ≤ Real.cos φ) : Real.cos R ≤ Real.cos (Real.arctan (T / Real.cos φ)) := by
  have htan : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR.1 hR.2
  have h1 : T / Real.cos φ ≤ Real.tan R := by
    rw [div_le_iff₀ hc, ← hT]
    exact mul_le_mul_of_nonneg_left h htan.le
  have h2 : Real.arctan (T / Real.cos φ) ≤ R := by
    have := Real.arctan_strictMono.monotone h1
    rwa [Real.arctan_tan (by linarith [hR.1, Real.pi_pos]) hR.2] at this
  have h3 := Real.arctan_strictMono.monotone (div_nonneg hT0 hc.le)
  rw [Real.arctan_zero] at h3
  exact Real.cos_le_cos_of_nonneg_of_le_pi h3 (by linarith [hR.2, Real.pi_pos]) h2

/-- The fraction `π/(3A)` of the extreme case is at least `cos R`. -/
private theorem IsEquilateral.cos_radius_le {δ A R : ℝ} (h : IsEquilateral δ A R) :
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
    have h3 := Real.arctan_strictMono.monotone (div_nonneg htd.le hca.le)
    rw [Real.arctan_zero] at h3
    exact Real.cos_le_cos_of_nonneg_of_le_pi h3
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

/-- A bounded measurable function is integrable on an interval. -/
private theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_const.mono_fun' (g := fun _ ↦ C) hf.aestronglyMeasurable (ae_of_all _ hC)

/-- A set that contains the slices `θ < ρ(φ)` has at least their area. -/
private theorem integral_le_surface {s : Set (Sph 2)} (hs : MeasurableSet s) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ φ, 0 ≤ ρ φ) (h1 : ∀ φ, ρ φ ≤ Real.pi)
    (h : ∀ φ ∈ Ioo (-Real.pi) Real.pi, ∀ θ ∈ Ioo 0 (ρ φ), sphPt φ θ ∈ s) :
    ∫ φ in (-Real.pi)..Real.pi, (1 - Real.cos (ρ φ)) ≤ (surface 2).real s := by
  have : 0 < Real.pi := Real.pi_pos
  have hm : Measurable fun φ ↦ 1 - Real.cos (ρ φ) := by fun_prop
  have hn : ∀ φ, 0 ≤ 1 - Real.cos (ρ φ) := fun φ ↦ by linarith [Real.cos_le_one (ρ φ)]
  have hi := (intervalIntegrable_of_bounded hm (C := 2) (fun φ ↦ by
    rw [Real.norm_of_nonneg (hn φ)]
    linarith [Real.neg_one_le_cos (ρ φ)]) (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, measureReal_def]
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 hi
  rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn), ← lintegral_indicator_one hs,
    lintegral_surface_two (measurable_one.indicator hs)]
  refine setLIntegral_mono' measurableSet_Ioo fun φ hφ ↦ ?_
  rw [← lintegral_Ioo_sin (h0 φ) (h1 φ)]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_right (h1 φ)))
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
  rw [indicator_of_mem (h φ hφ θ hθ), Pi.one_apply, one_mul]

/-- The integral over a period of a function supported on the arc `cos (x - φ) > cos ψ`. -/
private theorem integral_arc {r ψ : ℝ} (hψ : ψ ∈ Ioo 0 (Real.pi / 2)) (hr : Real.cos ψ = r)
    (G : ℝ → ℝ) (φ : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, (if r < Real.cos (x - φ) then G (Real.cos (x - φ)) else 0) =
      ∫ x in (-ψ)..ψ, G (Real.cos x) := by
  have : 0 < Real.pi := Real.pi_pos
  obtain ⟨hψ0, hψ1⟩ := hψ
  set k : ℝ → ℝ := fun x ↦ if r < Real.cos x then G (Real.cos x) else 0 with hk
  have hper : Function.Periodic k (2 * Real.pi) := fun x ↦ by
    simp only [hk, Real.cos_add_two_pi]
  have h1 : ∫ x in (-Real.pi)..Real.pi, k (x - φ) = ∫ x in (-Real.pi)..Real.pi, k x := by
    rw [intervalIntegral.integral_comp_sub_right]
    have := hper.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    rwa [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
  have h2 : EqOn k ((Ioo (-ψ) ψ).indicator fun x ↦ G (Real.cos x)) (Ioc (-Real.pi) Real.pi) := by
    intro x hx
    have hiff : r < Real.cos x ↔ x ∈ Ioo (-ψ) ψ := by
      rw [← hr, ← Real.cos_abs x, Real.strictAntiOn_cos.lt_iff_gt ⟨hψ0.le, by linarith⟩
        ⟨abs_nonneg x, abs_le.2 ⟨hx.1.le, hx.2⟩⟩, abs_lt, mem_Ioo]
    by_cases hx' : x ∈ Ioo (-ψ) ψ
    · rw [indicator_of_mem hx']
      exact ite_eq_left (hiff.2 hx')
    · rw [indicator_of_notMem hx']
      exact ite_eq_right (mt hiff.1 hx')
  change ∫ x in (-Real.pi)..Real.pi, k (x - φ) = _
  rw [h1, intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc h2,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith) (by linarith))),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- The cell is open. -/
private theorem measurableSet_cell (v : Sph 2) (R : ℝ) (W : Finset (Sph 2)) :
    MeasurableSet {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} := by
  have : {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} =
      cap v R ∩ ⋂ w ∈ W, {u | geoDist v u < geoDist w u} := by
    ext u
    simp [cap]
  rw [this]
  exact (isOpen_cap v R).measurableSet.inter (Finset.measurableSet_biInter _ fun w _ ↦
    (isOpen_lt (continuous_geoDist v) (continuous_geoDist w)).measurableSet)

/-- The inner product of the point of longitude `x` and colatitude `θ` with a point at distance
`2t` from the pole. -/
private theorem inner_far (φ x θ t : ℝ) :
    inner ℝ (sphPt φ (2 * t) : EuclideanSpace ℝ (Fin 3))
        (sphPt x θ : EuclideanSpace ℝ (Fin 3)) =
      Real.cos θ + 2 * Real.sin t *
        (Real.cos t * Real.sin θ * Real.cos (x - φ) - Real.sin t * Real.cos θ) := by
  rw [inner_sphPt, Real.sin_two_mul, Real.cos_two_mul', ← Real.cos_neg (x - φ), neg_sub]
  linear_combination (Real.cos θ) * Real.sin_sq_add_cos_sq t

/-- A point of colatitude `R` beyond the bisector is at distance less than `R` from the far
point. -/
private theorem geoDist_lt_of_tan_lt {R t φ x : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2))
    (ht : t ∈ Ioo 0 (Real.pi / 2)) (h : Real.tan t < Real.tan R * Real.cos (x - φ)) :
    geoDist (sphPt x R) (sphPt φ (2 * t)) < R := by
  have : 0 < Real.pi := Real.pi_pos
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have hcR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [hR.1], hR.2⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div,
    div_lt_div_iff₀ hct hcR] at h
  have hcos : Real.cos R < Real.cos (geoDist (sphPt φ (2 * t)) (sphPt x R)) := by
    rw [cos_geoDist, inner_far]
    have : 0 < 2 * Real.sin t * (Real.cos t * Real.sin R * Real.cos (x - φ) -
        Real.sin t * Real.cos R) := mul_pos (by positivity) (by linarith)
    linarith
  rw [geoDist_comm]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hR.1.le, by linarith [hR.2]⟩
    ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩).1 hcos

/-- A point of colatitude `θ` before the bisector is nearer to the pole than to the far point. -/
private theorem lt_geoDist_of_tan_lt {θ t φ x : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ht : t ∈ Ioo 0 (Real.pi / 2)) (h : Real.tan θ * Real.cos (x - φ) < Real.tan t) :
    θ < geoDist (sphPt φ (2 * t)) (sphPt x θ) := by
  have : 0 < Real.pi := Real.pi_pos
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div,
    div_lt_div_iff₀ hcθ hct] at h
  have hcos : Real.cos (geoDist (sphPt φ (2 * t)) (sphPt x θ)) < Real.cos θ := by
    rw [cos_geoDist, inner_far]
    have : 2 * Real.sin t * (Real.cos t * Real.sin θ * Real.cos (x - φ) -
        Real.sin t * Real.cos θ) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩
    ⟨hθ.1.le, by linarith [hθ.2]⟩).1 hcos

/-- Below the cut of the far point, a point of colatitude `θ < R` is before the bisector. -/
private theorem tan_mul_lt {R T θ C r : ℝ} (hθ : 0 < θ) (hθR : θ < R) (hR : R < Real.pi / 2)
    (hT : 0 < T) (hr : Real.tan R * r = T)
    (h : r < C → Real.cos (Real.arctan (T / C)) < Real.cos θ) : Real.tan θ * C < T := by
  have : 0 < Real.pi := Real.pi_pos
  have htθ : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ (by linarith)
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonneg_of_nonpos htθ.le hC).trans_lt hT
  by_cases hx : r < C
  · have hβ0 : 0 ≤ Real.arctan (T / C) := by
      have := Real.arctan_strictMono.monotone (div_nonneg hT.le hC.le)
      rwa [Real.arctan_zero] at this
    have hβ1 := Real.arctan_lt_pi_div_two (T / C)
    have hθβ : θ < Real.arctan (T / C) :=
      (Real.strictAntiOn_cos.lt_iff_gt ⟨hβ0, by linarith⟩ ⟨hθ.le, by linarith⟩).1 (h hx)
    have := Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hβ1⟩ hθβ
    rwa [Real.tan_arctan, lt_div_iff₀ hC] at this
  · have htR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hR
    have hθt : Real.tan θ < Real.tan R :=
      Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hR⟩ hθR
    calc Real.tan θ * C < Real.tan R * C := mul_lt_mul_of_pos_right hθt hC
      _ ≤ Real.tan R * r := mul_le_mul_of_nonneg_left (not_lt.1 hx) htR.le
      _ = T := hr

/-- `le_surface_cell` for the cell of the north pole. -/
private theorem IsEquilateral.le_surface_cell_north {δ A R : ℝ} (h : IsEquilateral δ A R)
    (W : Finset (Sph 2)) (hv : ∀ w ∈ W, δ ≤ geoDist northPole w)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ geoDist w w') :
    2 * Real.pi * (1 - Real.pi / (3 * A)) ≤
      (surface 2).real
        {u | geoDist northPole u < R ∧ ∀ w ∈ W, geoDist northPole u < geoDist w u} := by
  obtain ⟨hR0, hR1⟩ := h.radius_mem
  obtain ⟨hδ0, -⟩ := h.side_mem
  have : 0 < Real.pi := Real.pi_pos
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR0 hR1
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith, hR1⟩
  choose φ _ hφ using exists_sphPt_eq
  set t : Sph 2 → ℝ := fun w ↦ geoDist northPole w / 2 with ht
  set r : Sph 2 → ℝ := fun w ↦ Real.tan (t w) / Real.tan R with hr
  set ψ : Sph 2 → ℝ := fun w ↦ Real.arccos (r w)
  set N := W.filter fun w ↦ geoDist northPole w < 2 * R
  have hw : ∀ w, w = sphPt (φ w) (2 * t w) := fun w ↦ by
    have : 2 * t w = geoDist northPole w := by
      simp only [ht]
      ring
    rw [this]
    exact hφ w
  have hnear : ∀ w ∈ N, δ / 2 ≤ t w ∧ t w < R ∧ 0 < Real.tan (t w) ∧
      ψ w ∈ Ioo 0 (Real.pi / 2) ∧ Real.cos (ψ w) = r w ∧ Real.tan R * r w = Real.tan (t w) := by
    intro w hwN
    obtain ⟨hwW, hw2⟩ := Finset.mem_filter.1 hwN
    have h1 : δ / 2 ≤ t w := by
      simp only [ht]
      linarith [hv w hwW]
    have h2 : t w < R := by
      simp only [ht]
      linarith
    have htan : 0 < Real.tan (t w) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hlt : Real.tan (t w) < Real.tan R :=
      Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hR1⟩ h2
    have hr0 : 0 < r w := div_pos htan htanR
    have hr1 : r w < 1 := (div_lt_one htanR).2 hlt
    refine ⟨h1, h2, htan, ⟨Real.arccos_pos.2 hr1, Real.arccos_lt_pi_div_two.2 hr0⟩,
      Real.cos_arccos (by linarith) hr1.le, ?_⟩
    simp only [hr]
    rw [mul_div_cancel₀ _ htanR.ne']
  set k : Sph 2 → ℝ → ℝ := fun w x ↦ if r w < Real.cos (x - φ w) then
    Real.cos (Real.arctan (Real.tan (t w) / Real.cos (x - φ w))) - Real.cos R else 0 with hk
  set f : Sph 2 → ℝ → ℝ := fun w x ↦ if r w < Real.cos (x - φ w) then 1 else 0 with hf
  have hk0 : ∀ w ∈ N, ∀ x, 0 ≤ k w x := by
    intro w hwN x
    obtain ⟨-, -, htan, -, hcψ, hrR⟩ := hnear w hwN
    simp only [hk]
    split_ifs with hx
    · have hr0 : 0 < r w := div_pos htan htanR
      refine sub_nonneg.2 (cos_le_cos_arctan (ψ := ψ w) h.radius_mem ?_ htan.le
        (hr0.trans hx) ?_)
      · rw [hcψ, hrR]
      · rw [hcψ]
        exact hx.le
    · exact le_rfl
  have hkm : ∀ w, Measurable (k w) := fun w ↦
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      measurable_const
  have hfm : ∀ w, Measurable (f w) := fun w ↦
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      measurable_const
  have hki : ∀ w, IntervalIntegrable (k w) volume (-Real.pi) Real.pi := by
    intro w
    refine intervalIntegrable_of_bounded (hkm w) (C := 2) (fun x ↦ ?_) _ _
    simp only [hk, Real.norm_eq_abs]
    split_ifs
    · exact (abs_sub _ _).trans
        ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq one_add_one_eq_two)
    · norm_num
  have hfi : ∀ w, IntervalIntegrable (f w) volume (-Real.pi) Real.pi := by
    intro w
    refine intervalIntegrable_of_bounded (hfm w) (C := 1) (fun x ↦ ?_) _ _
    simp only [hf]
    split_ifs <;> norm_num
  -- the arcs of different points are disjoint
  have hdisj : ∀ x, ∑ w ∈ N, f w x ≤ 1 := by
    intro x
    have hfar : ∀ w ∈ N, r w < Real.cos (x - φ w) → geoDist (sphPt x R) w < R := by
      intro w hwN hx
      obtain ⟨h1, h2, -, -, -, hrR⟩ := hnear w hwN
      rw [hw w]
      refine geoDist_lt_of_tan_lt h.radius_mem ⟨by linarith, by linarith⟩ ?_
      rw [← hrR]
      exact mul_lt_mul_of_pos_left hx htanR
    have hu : geoDist (sphPt x R) northPole ≤ R := by
      rw [geoDist_comm, geoDist_northPole_sphPt x hR0.le (by linarith)]
    simp only [hf]
    rw [Finset.sum_boole]
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun w hw₁ w' hw₂ ↦ ?_)
    obtain ⟨hwN, hwx⟩ := Finset.mem_filter.1 hw₁
    obtain ⟨hwN', hwx'⟩ := Finset.mem_filter.1 hw₂
    have hwW := (Finset.mem_filter.1 hwN).1
    have hwW' := (Finset.mem_filter.1 hwN').1
    by_contra hne
    exact absurd (hW w hwW w' hwW' hne) (not_le.2 (h.not_three hu (hfar w hwN hwx)
      (hfar w' hwN' hwx') (hv w hwW) (hv w' hwW')))
  -- the slices of the cell
  set y : ℝ → ℝ := fun x ↦ Real.cos R + ∑ w ∈ N, k w x with hy
  have hym : Measurable y := measurable_const.add (Finset.measurable_sum _ fun w _ ↦ hkm w)
  have hyR : ∀ x, Real.cos R ≤ y x := fun x ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun w hwN ↦ hk0 w hwN x)
  have hslice := integral_le_surface (measurableSet_cell northPole R W)
    (ρ := fun x ↦ Real.arccos (y x)) (Real.continuous_arccos.measurable.comp hym)
    (fun x ↦ Real.arccos_nonneg _) (fun x ↦ Real.arccos_le_pi _) (by
      intro x _ θ hθ
      have hθ0 := hθ.1
      have hy1 : y x < 1 := Real.arccos_pos.1 (hθ0.trans hθ.2)
      have hyθ : y x < Real.cos θ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (Real.arccos_le_pi _) hθ.2
        rwa [Real.cos_arccos (by linarith [hyR x]) hy1.le] at this
      have hθR : θ < R :=
        (Real.strictAntiOn_cos.lt_iff_gt ⟨hR0.le, by linarith⟩
          ⟨hθ0.le, hθ.2.le.trans (Real.arccos_le_pi _)⟩).1 ((hyR x).trans_lt hyθ)
      have hd : geoDist northPole (sphPt x θ) = θ :=
        geoDist_northPole_sphPt x hθ0.le (by linarith)
      refine ⟨hd.trans_lt hθR, fun w hwW ↦ ?_⟩
      rw [hd]
      by_cases hwN : w ∈ N
      · obtain ⟨h1, h2, htan, -, -, hrR⟩ := hnear w hwN
        rw [hw w]
        refine lt_geoDist_of_tan_lt ⟨hθ0, by linarith⟩ ⟨by linarith, by linarith⟩
          (tan_mul_lt hθ0 hθR hR1 htan hrR fun hx ↦ ?_)
        have hkx : Real.cos R + k w x < Real.cos θ :=
          lt_of_le_of_lt (add_le_add le_rfl
            (Finset.single_le_sum (fun w' hw' ↦ hk0 w' hw' x) hwN)) hyθ
        simpa only [hk, ite_eq_left hx, add_sub_cancel] using hkx
      · have h2R : 2 * R ≤ geoDist northPole w :=
          not_lt.1 fun hlt ↦ hwN (Finset.mem_filter.2 ⟨hwW, hlt⟩)
        have htri := geoDist_triangle northPole (sphPt x θ) w
        rw [hd, geoDist_comm (sphPt x θ)] at htri
        linarith)
  have hci : ∀ c : ℝ, IntervalIntegrable (fun _ ↦ c) volume (-Real.pi) Real.pi :=
    fun _ ↦ intervalIntegrable_const
  have hsi : IntervalIntegrable (fun x ↦ ∑ w ∈ N, k w x) volume (-Real.pi) Real.pi := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum N fun w _ ↦ hki w
  have hfsi : IntervalIntegrable (fun x ↦ ∑ w ∈ N, f w x) volume (-Real.pi) Real.pi := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum N fun w _ ↦ hfi w
  have hlow : 2 * Real.pi * (1 - Real.cos R) - ∑ w ∈ N, ∫ x in (-Real.pi)..Real.pi, k w x ≤
      ∫ x in (-Real.pi)..Real.pi, (1 - Real.cos (Real.arccos (y x))) := by
    have hle : ∀ x, 1 - Real.cos R - ∑ w ∈ N, k w x ≤ 1 - Real.cos (Real.arccos (y x)) := by
      intro x
      have : Real.cos (Real.arccos (y x)) ≤ y x := by
        rcases le_total (y x) 1 with h1 | h1
        · rw [Real.cos_arccos (by linarith [hyR x]) h1]
        · rw [Real.arccos_of_one_le h1, Real.cos_zero]
          exact h1
      simp only [hy] at this ⊢
      linarith
    have hint : IntervalIntegrable (fun x ↦ 1 - Real.cos (Real.arccos (y x))) volume
        (-Real.pi) Real.pi := by
      refine intervalIntegrable_of_bounded (by fun_prop) (C := 2) (fun x ↦ ?_) _ _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (Real.arccos (y x)),
        Real.neg_one_le_cos (Real.arccos (y x))]
    refine le_of_eq_of_le ?_
      (intervalIntegral.integral_mono_on (by linarith) ((hci _).sub hsi) hint fun x _ ↦ hle x)
    rw [intervalIntegral.integral_sub (hci _) hsi,
      intervalIntegral.integral_finsetSum fun w _ ↦ hki w, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hIk : ∀ w ∈ N, ∫ x in (-Real.pi)..Real.pi, k w x ≤
      2 * ψ w * (Real.pi / (3 * A) - Real.cos R) := by
    intro w hwN
    obtain ⟨h1, h2, -, hψm, hcψ, hrR⟩ := hnear w hwN
    have := integral_arc hψm hcψ
      (fun c ↦ Real.cos (Real.arctan (Real.tan (t w) / c)) - Real.cos R) (φ w)
    exact this.trans_le (h.integral_segment_le h1 h2 hψm (by rw [hcψ, hrR]))
  have hIf : ∀ w ∈ N, ∫ x in (-Real.pi)..Real.pi, f w x = 2 * ψ w := by
    intro w hwN
    obtain ⟨-, -, -, hψm, hcψ, -⟩ := hnear w hwN
    refine (integral_arc hψm hcψ (fun _ ↦ 1) (φ w)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsum : ∑ w ∈ N, 2 * ψ w ≤ 2 * Real.pi := by
    rw [← Finset.sum_congr rfl hIf, ← intervalIntegral.integral_finsetSum fun w _ ↦ hfi w]
    refine (intervalIntegral.integral_mono_on (by linarith) hfsi (hci 1)
      fun x _ ↦ hdisj x).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htot : ∑ w ∈ N, ∫ x in (-Real.pi)..Real.pi, k w x ≤
      2 * Real.pi * (Real.pi / (3 * A) - Real.cos R) := by
    refine (Finset.sum_le_sum hIk).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 h.cos_radius_le)
  linarith

/-- **The area of a truncated Voronoi cell.** -/
theorem IsEquilateral.le_surface_cell {δ A R : ℝ} (h : IsEquilateral δ A R) (v : Sph 2)
    (W : Finset (Sph 2)) (hv : ∀ w ∈ W, δ ≤ geoDist v w)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ geoDist w w') :
    2 * Real.pi * (1 - Real.pi / (3 * A)) ≤
      (surface 2).real {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} := by
  classical
  obtain ⟨T, hT⟩ := exists_sphMap_eq v northPole
  have hnorth := h.le_surface_cell_north (W.image (sphMap T)) (by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    rw [← hT, geoDist_sphMap]
    exact hv a ha) (by
    intro w hw w' hw' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw'
    rw [geoDist_sphMap]
    exact hW a ha b hb fun hab ↦ hne (by rw [hab]))
  have heq : {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} =
      sphMap T ⁻¹' {u | geoDist northPole u < R ∧
        ∀ w ∈ W.image (sphMap T), geoDist northPole u < geoDist w u} := by
    ext u
    simp only [mem_ofPred_eq, preimage_ofPred_eq, Finset.forall_mem_image, ← hT, geoDist_sphMap]
  rw [heq, measureReal_def, (measurePreserving_sphMap T).measure_preimage
    (measurableSet_cell _ _ _).nullMeasurableSet]
  exact hnorth

/-- The cells of `n` points of `𝕊²` at mutual distances at least `δ`, contained in a set `S`
with a margin `R`: `n · 2π(1 - π/(3A)) ≤ σ(S)`. -/
theorem IsEquilateral.card_mul_le {δ A R : ℝ} (h : IsEquilateral δ A R) (V : Finset (Sph 2))
    (hV : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → δ ≤ geoDist v v') {S : Set (Sph 2)}
    (hVS : ∀ v ∈ V, cap v R ⊆ S) :
    V.card * (2 * Real.pi * (1 - Real.pi / (3 * A))) ≤ (surface 2).real S := by
  classical
  let cell : Sph 2 → Set (Sph 2) := fun v ↦
    {u | geoDist v u < R ∧ ∀ w ∈ V.erase v, geoDist v u < geoDist w u}
  have hd : Set.PairwiseDisjoint (V : Set (Sph 2)) cell := by
    intro v hv w hw hvw
    refine Set.disjoint_left.2 fun u hu hu' ↦ ?_
    exact lt_asymm (hu.2 w (Finset.mem_erase.2 ⟨hvw.symm, hw⟩))
      (hu'.2 v (Finset.mem_erase.2 ⟨hvw, hv⟩))
  calc (V.card : ℝ) * (2 * Real.pi * (1 - Real.pi / (3 * A)))
      = ∑ _v ∈ V, 2 * Real.pi * (1 - Real.pi / (3 * A)) := by simp
    _ ≤ ∑ v ∈ V, (surface 2).real (cell v) := by
        refine Finset.sum_le_sum fun v hv ↦ h.le_surface_cell v (V.erase v) ?_ ?_
        · intro w hw
          exact hV v hv w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
        · intro w hw w' hw'
          exact hV w (Finset.mem_of_mem_erase hw) w' (Finset.mem_of_mem_erase hw')
    _ = (surface 2).real (⋃ v ∈ V, cell v) := by
        rw [measureReal_biUnion_finset hd fun v _ ↦ measurableSet_cell v R _]
    _ ≤ (surface 2).real S :=
        measureReal_mono (iUnion₂_subset fun v hv _ hu ↦ hVS v hv hu.1)

end FeketeSphere
