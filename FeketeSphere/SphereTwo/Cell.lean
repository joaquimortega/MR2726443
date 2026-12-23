/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.SphereTwo.Coordinates
public import FeketeSphere.SphereTwo.EquilateralTriangle

/-!
# Voronoi cells of separated points of `𝕊²` (M13)

Let the points `v, w_1, w_2, …` of `𝕊²` be at mutual distances at least `δ`. The part of the Voronoi
cell of `v` at distance less than `R` from `v`, where `R` is the circumradius of the equilateral
triangle of side `δ`, has area at least `2π(1 - π/(3A))`, where `A` is the angle of that triangle
(`IsEquilateral.le_surface_cell`). This gives Fejes Tóth's bound, and it replaces in the local
estimate of the paper the inequality of Molnár. The sum over several cells is
`IsEquilateral.card_mul_le`.

The area is computed in spherical coordinates around `v`: each point `w` cuts from the slices of the
cap the colatitudes beyond the bisector of `v` and `w`; the arcs of longitudes that are cut by
different points are disjoint.

Reference: J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*,
Constr. Approx. 32 (2010), 513–521 (pp. 520–521).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace FeketeSphere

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

/-- The truncated Voronoi cell is measurable. -/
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
  · have hβ0 : 0 ≤ Real.arctan (T / C) := Real.arctan_nonneg.2 (div_nonneg hT.le hC.le)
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

/-! ### The area cut from the cap by one point

The point `sphPt φ (2t)` cuts from the slice of longitude `x` of the cap `B(N, R)` around the north
pole `N` the colatitudes beyond its bisector with `N`, if `cos (x - φ) > tan t / tan R`. -/

/-- The area cut from the slice of longitude `x`. -/
private def cutArea (R t φ x : ℝ) : ℝ :=
  if Real.tan t / Real.tan R < Real.cos (x - φ) then
    Real.cos (Real.arctan (Real.tan t / Real.cos (x - φ))) - Real.cos R else 0

/-- The indicator of the arc of longitudes where the slice is cut. -/
private def arcIndicator (R t φ x : ℝ) : ℝ :=
  if Real.tan t / Real.tan R < Real.cos (x - φ) then 1 else 0

/-- Half the angle `ψ = arccos (tan t / tan R)` of the arc. -/
private lemma half_arc_spec {R t : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2)) (ht : t ∈ Ioo 0 R) :
    0 < Real.tan t / Real.tan R ∧
      Real.arccos (Real.tan t / Real.tan R) ∈ Ioo 0 (Real.pi / 2) ∧
      Real.cos (Real.arccos (Real.tan t / Real.tan R)) = Real.tan t / Real.tan R ∧
      Real.tan R * (Real.tan t / Real.tan R) = Real.tan t := by
  have := Real.pi_pos
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR.1 hR.2
  have htan : 0 < Real.tan t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 (ht.2.trans hR.2)
  have hlt : Real.tan t < Real.tan R :=
    Real.strictMonoOn_tan ⟨by linarith [ht.1], ht.2.trans hR.2⟩ ⟨by linarith [hR.1], hR.2⟩ ht.2
  have hr0 : 0 < Real.tan t / Real.tan R := div_pos htan htanR
  have hr1 : Real.tan t / Real.tan R < 1 := (div_lt_one htanR).2 hlt
  exact ⟨hr0, ⟨Real.arccos_pos.2 hr1, Real.arccos_lt_pi_div_two.2 hr0⟩,
    Real.cos_arccos (by linarith) hr1.le, mul_div_cancel₀ _ htanR.ne'⟩

private lemma cutArea_nonneg {R t : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2)) (ht : t ∈ Ioo 0 R)
    (φ x : ℝ) : 0 ≤ cutArea R t φ x := by
  obtain ⟨hr0, -, hcψ, hrR⟩ := half_arc_spec hR ht
  unfold cutArea
  split_ifs with hx
  · refine sub_nonneg.2 (cos_le_cos_arctan (ψ := Real.arccos (Real.tan t / Real.tan R)) hR ?_
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht.1.le (ht.2.trans hR.2).le)
      (hr0.trans hx) ?_)
    · rw [hcψ, hrR]
    · rw [hcψ]
      exact hx.le
  · exact le_rfl

private lemma measurable_cutArea (R t φ : ℝ) : Measurable (cutArea R t φ) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

private lemma measurable_arcIndicator (R t φ : ℝ) : Measurable (arcIndicator R t φ) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const

private lemma intervalIntegrable_cutArea (R t φ a b : ℝ) :
    IntervalIntegrable (cutArea R t φ) volume a b := by
  refine intervalIntegrable_of_bounded (measurable_cutArea R t φ) (C := 2) (fun x ↦ ?_) _ _
  unfold cutArea
  rw [Real.norm_eq_abs]
  split_ifs
  · exact (abs_sub _ _).trans
      ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq one_add_one_eq_two)
  · norm_num

private lemma intervalIntegrable_arcIndicator (R t φ a b : ℝ) :
    IntervalIntegrable (arcIndicator R t φ) volume a b := by
  refine intervalIntegrable_of_bounded (measurable_arcIndicator R t φ) (C := 1) (fun x ↦ ?_) _ _
  unfold arcIndicator
  split_ifs <;> norm_num

/-- The length of the arc is `2ψ`. -/
private lemma integral_arcIndicator {R t : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2)) (ht : t ∈ Ioo 0 R)
    (φ : ℝ) : ∫ x in (-Real.pi)..Real.pi, arcIndicator R t φ x =
      2 * Real.arccos (Real.tan t / Real.tan R) := by
  obtain ⟨-, hψ, hcψ, -⟩ := half_arc_spec hR ht
  refine (integral_arc hψ hcψ (fun _ ↦ 1) φ).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The area cut by one point is at most the fraction `ψ/π` of `2π (π/(3A) - cos R)`. -/
private lemma IsEquilateral.integral_cutArea_le {δ A R t : ℝ} (h : IsEquilateral δ A R)
    (ht : δ / 2 ≤ t) (htR : t < R) (φ : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, cutArea R t φ x ≤
      2 * Real.arccos (Real.tan t / Real.tan R) * (Real.pi / (3 * A) - Real.cos R) := by
  have ht0 : 0 < t := lt_of_lt_of_le (half_pos h.side_mem.1) ht
  obtain ⟨-, hψ, hcψ, hrR⟩ := half_arc_spec h.radius_mem ⟨ht0, htR⟩
  have := integral_arc hψ hcψ
    (fun c ↦ Real.cos (Real.arctan (Real.tan t / c)) - Real.cos R) φ
  exact this.trans_le (h.integral_segment_le ht htR hψ (by rw [hcψ, hrR]))

/-! ### The cell of the north pole -/

/-- The arcs cut by points at mutual distances at least `δ` are disjoint. -/
private lemma IsEquilateral.sum_arcIndicator_le_one {δ A R : ℝ} (h : IsEquilateral δ A R)
    (N : Finset (Sph 2)) (φ t : Sph 2 → ℝ) (hw : ∀ w ∈ N, w = sphPt (φ w) (2 * t w))
    (ht : ∀ w ∈ N, t w ∈ Ioo 0 R) (hv : ∀ w ∈ N, δ ≤ geoDist northPole w)
    (hW : ∀ w ∈ N, ∀ w' ∈ N, w ≠ w' → δ ≤ geoDist w w') (x : ℝ) :
    ∑ w ∈ N, arcIndicator R (t w) (φ w) x ≤ 1 := by
  obtain ⟨hR0, hR1⟩ := h.radius_mem
  have : 0 < Real.pi := Real.pi_pos
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR0 hR1
  have hfar : ∀ w ∈ N, Real.tan (t w) / Real.tan R < Real.cos (x - φ w) →
      geoDist (sphPt x R) w < R := by
    intro w hwN hx
    obtain ⟨ht0, htR⟩ := ht w hwN
    obtain ⟨-, -, -, hrR⟩ := half_arc_spec h.radius_mem (ht w hwN)
    have h1 := geoDist_lt_of_tan_lt (t := t w) (φ := φ w) (x := x) h.radius_mem
      ⟨ht0, htR.trans hR1⟩ (hrR.symm.trans_lt (mul_lt_mul_of_pos_left hx htanR))
    rwa [← hw w hwN] at h1
  have hu : geoDist (sphPt x R) northPole ≤ R := by
    rw [geoDist_comm, geoDist_northPole_sphPt x hR0.le (by linarith)]
  unfold arcIndicator
  rw [Finset.sum_boole]
  refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun w hw₁ w' hw₂ ↦ ?_)
  obtain ⟨hwN, hwx⟩ := Finset.mem_filter.1 hw₁
  obtain ⟨hwN', hwx'⟩ := Finset.mem_filter.1 hw₂
  by_contra hne
  exact absurd (hW w hwN w' hwN' hne) (not_le.2 (h.not_three hu (hfar w hwN hwx)
    (hfar w' hwN' hwx') (hv w hwN) (hv w' hwN')))

/-- The sum of the areas cut by the points is at most `2π (π/(3A) - cos R)`. -/
private lemma IsEquilateral.sum_integral_cutArea_le {δ A R : ℝ} (h : IsEquilateral δ A R)
    (N : Finset (Sph 2)) (φ t : Sph 2 → ℝ) (hw : ∀ w ∈ N, w = sphPt (φ w) (2 * t w))
    (ht : ∀ w ∈ N, δ / 2 ≤ t w ∧ t w < R) (hv : ∀ w ∈ N, δ ≤ geoDist northPole w)
    (hW : ∀ w ∈ N, ∀ w' ∈ N, w ≠ w' → δ ≤ geoDist w w') :
    ∑ w ∈ N, ∫ x in (-Real.pi)..Real.pi, cutArea R (t w) (φ w) x ≤
      2 * Real.pi * (Real.pi / (3 * A) - Real.cos R) := by
  have : 0 < Real.pi := Real.pi_pos
  have ht' : ∀ w ∈ N, t w ∈ Ioo 0 R := fun w hwN ↦
    ⟨lt_of_lt_of_le (half_pos h.side_mem.1) (ht w hwN).1, (ht w hwN).2⟩
  have hsum : ∑ w ∈ N, 2 * Real.arccos (Real.tan (t w) / Real.tan R) ≤ 2 * Real.pi := by
    rw [← Finset.sum_congr rfl fun w hwN ↦ integral_arcIndicator h.radius_mem (ht' w hwN) (φ w),
      ← intervalIntegral.integral_finsetSum fun w _ ↦ intervalIntegrable_arcIndicator ..]
    have hi : IntervalIntegrable (fun x ↦ ∑ w ∈ N, arcIndicator R (t w) (φ w) x) volume
        (-Real.pi) Real.pi := by
      simpa only [Finset.sum_fn] using
        IntervalIntegrable.sum N fun w _ ↦ intervalIntegrable_arcIndicator R (t w) (φ w) _ _
    refine (intervalIntegral.integral_mono_on (by linarith) hi (intervalIntegrable_const (c := 1))
      fun x _ ↦ h.sum_arcIndicator_le_one N φ t hw ht' hv hW x).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine (Finset.sum_le_sum fun w hwN ↦
    h.integral_cutArea_le (ht w hwN).1 (ht w hwN).2 (φ w)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 h.cos_radius_le)

/-- The slice `θ < arccos (cos R + ∑_w k_w x)` is contained in the cell, `k_w` the area cut by the
point `w ∈ N`; the points out of `N` are too far to cut the cap. -/
private lemma mem_cell_of_lt_slice {R : ℝ} (hR : R ∈ Ioo 0 (Real.pi / 2))
    (W N : Finset (Sph 2)) (φ t : Sph 2 → ℝ) (hw : ∀ w ∈ N, w = sphPt (φ w) (2 * t w))
    (ht : ∀ w ∈ N, t w ∈ Ioo 0 R) (hfar : ∀ w ∈ W, w ∉ N → 2 * R ≤ geoDist northPole w)
    (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.arccos (Real.cos R + ∑ w ∈ N, cutArea R (t w) (φ w) x))) :
    sphPt x θ ∈ {u | geoDist northPole u < R ∧ ∀ w ∈ W, geoDist northPole u < geoDist w u} := by
  obtain ⟨hR0, hR1⟩ := hR
  have : 0 < Real.pi := Real.pi_pos
  have hk0 : ∀ w ∈ N, 0 ≤ cutArea R (t w) (φ w) x := fun w hwN ↦
    cutArea_nonneg ⟨hR0, hR1⟩ (ht w hwN) _ _
  set y := Real.cos R + ∑ w ∈ N, cutArea R (t w) (φ w) x
  have hyR : Real.cos R ≤ y := le_add_of_nonneg_right (Finset.sum_nonneg hk0)
  have hθ0 := hθ.1
  have hy1 : y < 1 := Real.arccos_pos.1 (hθ0.trans hθ.2)
  have hcosR : 0 ≤ Real.cos R := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hR1.le⟩
  have hyθ : y < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (Real.arccos_le_pi _) hθ.2
    rwa [Real.cos_arccos (by linarith) hy1.le] at this
  have hθR : θ < R :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨hR0.le, by linarith⟩
      ⟨hθ0.le, hθ.2.le.trans (Real.arccos_le_pi _)⟩).1 (hyR.trans_lt hyθ)
  have hd : geoDist northPole (sphPt x θ) = θ :=
    geoDist_northPole_sphPt x hθ0.le (by linarith)
  refine ⟨hd.trans_lt hθR, fun w hwW ↦ ?_⟩
  rw [hd]
  by_cases hwN : w ∈ N
  · obtain ⟨ht0, htR⟩ := ht w hwN
    obtain ⟨-, -, -, hrR⟩ := half_arc_spec ⟨hR0, hR1⟩ (ht w hwN)
    have htan : 0 < Real.tan (t w) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two ht0 (htR.trans hR1)
    have h1 := lt_geoDist_of_tan_lt (θ := θ) (t := t w) (φ := φ w) (x := x)
      ⟨hθ0, hθR.trans hR1⟩ ⟨ht0, htR.trans hR1⟩
      (tan_mul_lt hθ0 hθR hR1 htan hrR fun hx ↦ by
        have hkx : Real.cos R + cutArea R (t w) (φ w) x < Real.cos θ :=
          lt_of_le_of_lt (add_le_add le_rfl (Finset.single_le_sum hk0 hwN)) hyθ
        simpa only [cutArea, ite_eq_left hx, add_sub_cancel] using hkx)
    rwa [← hw w hwN] at h1
  · have h2R := hfar w hwW hwN
    have htri := geoDist_triangle northPole (sphPt x θ) w
    rw [hd, geoDist_comm (sphPt x θ)] at htri
    linarith

/-- The area of the slices `θ < arccos (c + ∑_w k_w x)` is at least `2π (1 - c)` minus the areas
`∫ k_w`. -/
private lemma le_integral_slices {ι : Type*} (N : Finset ι) {c : ℝ} (hc : -1 ≤ c)
    (k : ι → ℝ → ℝ) (hk0 : ∀ w ∈ N, ∀ x, 0 ≤ k w x) (hkm : ∀ w, Measurable (k w))
    (hki : ∀ w, IntervalIntegrable (k w) volume (-Real.pi) Real.pi) :
    2 * Real.pi * (1 - c) - ∑ w ∈ N, ∫ x in (-Real.pi)..Real.pi, k w x ≤
      ∫ x in (-Real.pi)..Real.pi, (1 - Real.cos (Real.arccos (c + ∑ w ∈ N, k w x))) := by
  have : 0 < Real.pi := Real.pi_pos
  have hci : IntervalIntegrable (fun _ ↦ 1 - c) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hsi : IntervalIntegrable (fun x ↦ ∑ w ∈ N, k w x) volume (-Real.pi) Real.pi := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum N fun w _ ↦ hki w
  have hle : ∀ x, 1 - c - ∑ w ∈ N, k w x ≤
      1 - Real.cos (Real.arccos (c + ∑ w ∈ N, k w x)) := by
    intro x
    have h0 : 0 ≤ ∑ w ∈ N, k w x := Finset.sum_nonneg fun w hwN ↦ hk0 w hwN x
    have : Real.cos (Real.arccos (c + ∑ w ∈ N, k w x)) ≤ c + ∑ w ∈ N, k w x := by
      rcases le_total (c + ∑ w ∈ N, k w x) 1 with h1 | h1
      · rw [Real.cos_arccos (by linarith) h1]
      · rw [Real.arccos_of_one_le h1, Real.cos_zero]
        exact h1
    linarith
  have hint : IntervalIntegrable
      (fun x ↦ 1 - Real.cos (Real.arccos (c + ∑ w ∈ N, k w x))) volume (-Real.pi) Real.pi := by
    refine intervalIntegrable_of_bounded (by fun_prop) (C := 2) (fun x ↦ ?_) _ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one (Real.arccos (c + ∑ w ∈ N, k w x)),
      Real.neg_one_le_cos (Real.arccos (c + ∑ w ∈ N, k w x))]
  refine le_of_eq_of_le ?_
    (intervalIntegral.integral_mono_on (by linarith) (hci.sub hsi) hint fun x _ ↦ hle x)
  rw [intervalIntegral.integral_sub hci hsi,
    intervalIntegral.integral_finsetSum fun w _ ↦ hki w, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- `le_surface_cell` for the cell of the north pole. -/
private theorem IsEquilateral.le_surface_cell_north {δ A R : ℝ} (h : IsEquilateral δ A R)
    (W : Finset (Sph 2)) (hv : ∀ w ∈ W, δ ≤ geoDist northPole w)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ geoDist w w') :
    2 * Real.pi * (1 - Real.pi / (3 * A)) ≤
      (surface 2).real
        {u | geoDist northPole u < R ∧ ∀ w ∈ W, geoDist northPole u < geoDist w u} := by
  have hδ0 := h.side_mem.1
  choose φ _ hφ using exists_sphPt_eq
  set t : Sph 2 → ℝ := fun w ↦ geoDist northPole w / 2 with ht
  set N := W.filter fun w ↦ geoDist northPole w < 2 * R
  have hsub : ∀ w ∈ N, w ∈ W := fun w hwN ↦ (Finset.mem_filter.1 hwN).1
  have hw : ∀ w ∈ N, w = sphPt (φ w) (2 * t w) := fun w _ ↦ by
    have : 2 * t w = geoDist northPole w := by
      simp only [ht]
      ring
    rw [this]
    exact hφ w
  have hnear : ∀ w ∈ N, δ / 2 ≤ t w ∧ t w < R := by
    intro w hwN
    obtain ⟨hwW, hw2⟩ := Finset.mem_filter.1 hwN
    constructor <;> simp only [ht] <;> linarith [hv w hwW]
  have hnear' : ∀ w ∈ N, t w ∈ Ioo 0 R := fun w hwN ↦
    ⟨lt_of_lt_of_le (half_pos hδ0) (hnear w hwN).1, (hnear w hwN).2⟩
  set k : Sph 2 → ℝ → ℝ := fun w ↦ cutArea R (t w) (φ w) with hk
  have hslice := integral_le_surface (measurableSet_cell northPole R W)
    (ρ := fun x ↦ Real.arccos (Real.cos R + ∑ w ∈ N, k w x))
    (Real.continuous_arccos.measurable.comp (measurable_const.add
      (Finset.measurable_sum _ fun w _ ↦ measurable_cutArea _ _ _)))
    (fun x ↦ Real.arccos_nonneg _) (fun x ↦ Real.arccos_le_pi _) fun x _ θ hθ ↦
      mem_cell_of_lt_slice h.radius_mem W N φ t hw hnear'
        (fun w hwW hwN ↦ not_lt.1 fun hlt ↦ hwN (Finset.mem_filter.2 ⟨hwW, hlt⟩)) x hθ
  have hlow := le_integral_slices N (Real.neg_one_le_cos R) k
    (fun w hwN x ↦ cutArea_nonneg h.radius_mem (hnear' w hwN) _ _)
    (fun w ↦ measurable_cutArea _ _ _) (fun w ↦ intervalIntegrable_cutArea ..)
  have htot := h.sum_integral_cutArea_le N φ t hw hnear (fun w hwN ↦ hv w (hsub w hwN))
    (fun w hwN w' hwN' ↦ hW w (hsub w hwN) w' (hsub w' hwN'))
  simp only [hk] at hslice hlow
  linarith

/-- **The area of a truncated Voronoi cell.** -/
theorem IsEquilateral.le_surface_cell {δ A R : ℝ} (h : IsEquilateral δ A R) (v : Sph 2)
    (W : Finset (Sph 2)) (hv : ∀ w ∈ W, δ ≤ geoDist v w)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ geoDist w w') :
    2 * Real.pi * (1 - Real.pi / (3 * A)) ≤
      (surface 2).real {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} := by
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
