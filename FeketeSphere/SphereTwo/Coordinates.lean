/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.CapMeasure

/-!
# Spherical coordinates in `𝕊²` (M12)

`∫ g dσ = ∫_{-π}^{π} ∫_0^π g(φ, θ) sin θ dθ dφ` (`lintegral_surface_two`), and the measure of
`𝕊²` and of its caps (`surface_two_real_univ`, `surface_two_real_cap`).

The integral of `x ↦ g(x/|x|)` over the unit ball of `ℝ³` is computed in two ways: in polar
coordinates of `ℝ³`, and in spherical coordinates obtained by two successive changes to polar
coordinates of the plane (`lintegral_eq_lintegral_sphPt`). Both sides carry the same factor
`∫_0^1 R² dR`, which is cancelled without being evaluated.

Reference: J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*,
Constr. Approx. 32 (2010), 513–521 (pp. 520–521 work in `𝕊²`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace FeketeSphere

/-- The point of `𝕊²` with longitude `φ` and colatitude `θ`. -/
def sphPt (φ θ : ℝ) : Sph 2 :=
  ⟨!₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ⟩

/-- The north pole. -/
def northPole : Sph 2 := sphPt 0 0

/-- The inner product of two points of `𝕊²` in spherical coordinates. -/
theorem inner_sphPt (φ θ φ' θ' : ℝ) :
    inner ℝ (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) (sphPt φ' θ' : EuclideanSpace ℝ (Fin 3)) =
      Real.sin θ * Real.sin θ' * Real.cos (φ - φ') + Real.cos θ * Real.cos θ' := by
  simp only [sphPt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val, Real.cos_sub]
  ring

/-- The colatitude is the distance to the north pole. -/
theorem geoDist_northPole_sphPt (φ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    geoDist northPole (sphPt φ θ) = θ := by
  rw [geoDist, northPole, inner_sphPt]
  simp [Real.arccos_cos h0 h1]

/-- Every point of `𝕊²` has spherical coordinates, with its distance to the north pole as
colatitude. -/
theorem exists_sphPt_eq (u : Sph 2) : ∃ φ : ℝ, φ ∈ Ioc (-Real.pi) Real.pi ∧
    u = sphPt φ (geoDist northPole u) := by
  set x := (u : EuclideanSpace ℝ (Fin 3)) 0 with hx
  set y := (u : EuclideanSpace ℝ (Fin 3)) 1 with hy
  set h := (u : EuclideanSpace ℝ (Fin 3)) 2 with hh
  have hsum : x ^ 2 + y ^ 2 + h ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at this
    rw [hx, hy, hh, ← this, one_pow]
  have hθ : geoDist northPole u = Real.arccos h := by
    rw [geoDist, northPole]
    congr 1
    simp [sphPt, PiLp.inner_apply, Fin.sum_univ_three, hh]
  set z : ℂ := ⟨x, y⟩ with hz
  have hsin : Real.sin (Real.arccos h) = ‖z‖ := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_apply, hz]
    congr 1
    linear_combination -hsum
  have hcos : Real.cos (Real.arccos h) = h :=
    Real.cos_arccos (by nlinarith [sq_nonneg x, sq_nonneg y])
      (by nlinarith [sq_nonneg x, sq_nonneg y])
  refine ⟨z.arg, Complex.arg_mem_Ioc z, ?_⟩
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [hθ]
  fin_cases i
  · change x = Real.sin (Real.arccos h) * Real.cos z.arg
    rw [hsin, Complex.norm_mul_cos_arg]
  · change y = Real.sin (Real.arccos h) * Real.sin z.arg
    rw [hsin, Complex.norm_mul_sin_arg]
  · change h = Real.cos (Real.arccos h)
    rw [hcos]

/-- The spherical coordinates are continuous. -/
theorem continuous_sphPt : Continuous fun x : ℝ × ℝ ↦ sphPt x.1 x.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ ↦ Real.sin x.2 * Real.cos x.1)
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ ↦ Real.sin x.2 * Real.sin x.1)
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ ↦ Real.cos x.2)

/-- Integration in `ℝ³`, the third coordinate being integrated first. -/
private theorem lintegral_three {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ h : ℝ, ∫⁻ q : ℝ × ℝ, F !₂[q.1, q.2, h] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have hF' : Measurable fun p : Fin 3 → ℝ ↦ F (WithLp.toLp 2 p) :=
    hF.comp (PiLp.continuous_toLp 2 _).measurable
  have h3 : Measurable fun x : ℝ × (Fin 2 → ℝ) ↦
      F (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm x)) :=
    hF'.comp (MeasurableEquiv.measurable _)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hF, ← h1.lintegral_comp hF',
    Measure.volume_eq_prod, lintegral_prod _ h3.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  rw [← h2.lintegral_comp (f := fun y ↦ F (WithLp.toLp 2
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm (h, y))))
    (h3.comp measurable_prodMk_left)]
  refine lintegral_congr fun q ↦ ?_
  have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
      (h, MeasurableEquiv.finTwoArrow.symm q) = ![q.1, q.2, h] := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun p ↦ F (WithLp.toLp 2 p)) this

/-- Integration in the plane in polar coordinates, as an iterated integral. -/
private theorem lintegral_plane {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * f (s * Real.cos φ, s * Real.sin φ) := by
  rw [← lintegral_comp_polarCoord_symm f, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod_symm]
  · simp only [polarCoord_symm_apply, smul_eq_mul]
  · have : Measurable fun p : ℝ × ℝ ↦ f (polarCoord.symm p) :=
      hf.comp continuous_polarCoord_symm.measurable
    exact (measurable_fst.ennreal_ofReal.smul this).aemeasurable

/-- The half-plane `s > 0`, with the area element `s ds dh`, in polar coordinates. -/
private theorem lintegral_halfPlane {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * f s h =
      ∫⁻ θ in Ioo 0 Real.pi, ∫⁻ R in Ioi (0 : ℝ),
        ENNReal.ofReal (R ^ 2) * f (R * Real.sin θ) (R * Real.cos θ) *
          ENNReal.ofReal (Real.sin θ) := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun q ↦ (Ioi (0 : ℝ)).indicator
    (fun s ↦ ENNReal.ofReal s * f s q.1) q.2 with hG
  have hGm : Measurable G := by
    have : G = (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator
        fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2 * f q.2 q.1 := by
      ext q; rfl
    rw [this]
    exact (measurable_snd.ennreal_ofReal.mul (hf.comp measurable_swap)).indicator
      (measurable_snd measurableSet_Ioi)
  have h1 : ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * f s h = ∫⁻ q, G q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGm.aemeasurable]
    exact lintegral_congr fun h ↦ (lintegral_indicator measurableSet_Ioi _).symm
  rw [h1, lintegral_plane hGm, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · have hθ' : θ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [indicator_of_mem hθ, indicator_of_mem hθ']
    refine setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hm : R * Real.sin θ ∈ Ioi (0 : ℝ) := mul_pos hR hs
    simp only [hG, indicator_of_mem hm]
    rw [sq, ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul hR.le]
    ring
  · rw [indicator_of_notMem hθ]
    by_cases hθ' : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ']
      have hs : Real.sin θ ≤ 0 := by
        have h0 : θ ≤ 0 := not_lt.1 fun h ↦ hθ ⟨h, hθ'.2⟩
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hθ'.1.le
      refine setLIntegral_eq_zero measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
      have hm : R * Real.sin θ ∉ Ioi (0 : ℝ) :=
        not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hR.le hs)
      simp only [hG, indicator_of_notMem hm, mul_zero, Pi.zero_apply]
    · rw [indicator_of_notMem hθ']

/-- Integration in `ℝ³` in spherical coordinates. -/
private theorem lintegral_eq_lintegral_sphPt {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      (∫⁻ R in Ioi (0 : ℝ),
        ENNReal.ofReal (R ^ 2) * F (R • (sphPt φ θ : EuclideanSpace ℝ (Fin 3)))) *
        ENNReal.ofReal (Real.sin θ) := by
  have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ F !₂[p.2.1, p.2.2, p.1] :=
    hF.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable
  have hw : Measurable fun p : ℝ × ℝ × ℝ ↦
      F !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1] :=
    hv.comp (f := fun p : ℝ × ℝ × ℝ ↦
      (p.2.1, p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1)) (by fun_prop)
  have hk : Measurable fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal p.2.2 * F !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1] :=
    (measurable_snd.comp measurable_snd).ennreal_ofReal.mul hw
  have hk' : Measurable fun p : ℝ × ℝ ↦ ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * F !₂[s * Real.cos p.1, s * Real.sin p.1, p.2] :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal q.2 * F !₂[q.2 * Real.cos q.1.1, q.2 * Real.sin q.1.1, q.1.2])
      (hk.comp MeasurableEquiv.prodAssoc.measurable)
  have h1 : ∫⁻ x, F x = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h] := by
    have h0 : ∀ h : ℝ, ∫⁻ q : ℝ × ℝ, F !₂[q.1, q.2, h] =
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h] :=
      fun h ↦ lintegral_plane (f := fun q : ℝ × ℝ ↦ F !₂[q.1, q.2, h])
        (hv.comp (f := fun q : ℝ × ℝ ↦ (h, q)) measurable_prodMk_left)
    have hsw : Measurable (Function.uncurry fun h φ : ℝ ↦ ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h]) :=
      hk'.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) measurable_swap
    simp only [lintegral_three hF, h0]
    exact lintegral_lintegral_swap hsw.aemeasurable
  rw [h1]
  refine lintegral_congr fun φ ↦ ?_
  have hf : Measurable (Function.uncurry fun s h : ℝ ↦
      F !₂[s * Real.cos φ, s * Real.sin φ, h]) :=
    hv.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1 * Real.cos φ, p.1 * Real.sin φ)) (by fun_prop)
  rw [lintegral_halfPlane hf]
  refine lintegral_congr fun θ ↦ ?_
  have hpt : ∀ R : ℝ, !₂[R * Real.sin θ * Real.cos φ, R * Real.sin θ * Real.sin φ,
      R * Real.cos θ] = R • (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) := by
    intro R
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [sphPt, mul_assoc]
  simp only [hpt]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- **Integration in spherical coordinates**: `∫ g dσ = ∫_{-π}^{π} ∫_0^π g(φ, θ) sin θ dθ dφ`.
-/
theorem lintegral_surface_two {g : Sph 2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂(surface 2) = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  set c : ℝ≥0∞ := ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ 2)
  have hc0 : c ≠ 0 := by
    refine ((setLIntegral_pos_iff (by fun_prop)).2 ?_).ne'
    have : Function.support (fun R : ℝ ↦ ENNReal.ofReal (R ^ 2)) ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.2 fun R hR ↦ (ENNReal.ofReal_pos.2 (pow_pos hR.1 2)).ne'
    rw [this]
    simp
  have hctop : c ≠ ∞ := by
    refine (setLIntegral_lt_top_of_le_nnreal (by simp) ⟨1, fun R hR ↦ ?_⟩).ne
    rw [ENNReal.coe_one, ENNReal.ofReal_le_one]
    exact pow_le_one₀ hR.1.le hR.2.le
  set G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := Function.extend Subtype.val g 0
  have hGm : Measurable G :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurable_extend hg
      measurable_const
  set F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    (ball 0 1).indicator fun x ↦ G (‖x‖⁻¹ • x) with hF
  have hFm : Measurable F :=
    (hGm.comp (measurable_norm.inv.smul measurable_id)).indicator measurableSet_ball
  have hFr : ∀ (u : Sph 2) {R : ℝ}, 0 < R →
      F (R • (u : EuclideanSpace ℝ (Fin 3))) = (Iio 1).indicator (fun _ ↦ g u) R := by
    intro u R hR
    have hn : ‖R • (u : EuclideanSpace ℝ (Fin 3))‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere, mul_one]
    have hGu : G (u : EuclideanSpace ℝ (Fin 3)) = g u :=
      Subtype.val_injective.extend_apply _ _ _
    by_cases h1 : R < 1
    · rw [hF, indicator_of_mem (mem_ball_zero_iff.2 (hn.trans_lt h1)),
        indicator_of_mem (show R ∈ Iio 1 from h1), hn, inv_smul_smul₀ hR.ne', hGu]
    · rw [hF, indicator_of_notMem (fun h ↦ h1 (hn ▸ mem_ball_zero_iff.1 h)),
        indicator_of_notMem (show R ∉ Iio 1 from h1)]
  have hrad : ∀ u : Sph 2, ∫⁻ R in Ioi (0 : ℝ),
      ENNReal.ofReal (R ^ 2) * F (R • (u : EuclideanSpace ℝ (Fin 3))) = c * g u := by
    intro u
    have : ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * F (R • (u : EuclideanSpace ℝ (Fin 3))) =
        ∫⁻ R in Ioi (0 : ℝ), (Iio 1).indicator (fun R ↦ ENNReal.ofReal (R ^ 2) * g u) R := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
      simp only [hFr u hR, indicator_apply, mul_ite, mul_zero]
    rw [this, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      lintegral_mul_const _ (by fun_prop)]
  have hA : ∫⁻ x, F x = c * ∫⁻ u, g u ∂(surface 2) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hFm,
      ← lintegral_const_mul c hg]
    refine lintegral_congr fun u ↦ ?_
    rw [finrank_euclideanSpace_fin]
    exact hrad u
  have hB : ∫⁻ x, F x = c * ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
    rw [lintegral_eq_lintegral_sphPt hFm, ← lintegral_const_mul' c _ hctop]
    refine lintegral_congr fun φ ↦ ?_
    rw [← lintegral_const_mul' c _ hctop]
    exact lintegral_congr fun θ ↦ by rw [hrad, mul_assoc]
  exact (ENNReal.mul_right_inj hc0 hctop).1 (hA.symm.trans hB)

/-- `∫_0^r sin θ dθ = 1 - cos r`, for the lower integral. -/
theorem lintegral_Ioo_sin {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ Real.pi) :
    ∫⁻ θ in Ioo 0 r, ENNReal.ofReal (Real.sin θ) = ENNReal.ofReal (1 - Real.cos r) := by
  have hi : IntegrableOn Real.sin (Ioc 0 r) :=
    Real.continuous_sin.integrableOn_Ioc
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi,
    ← intervalIntegral.integral_of_le h0, integral_sin, Real.cos_zero]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ ↦ ?_)
  exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans h1)

/-- The area of `𝕊²` is `4π`. -/
theorem surface_two_real_univ : (surface 2).real univ = 4 * Real.pi := by
  have h : surface 2 univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [← lintegral_one, lintegral_surface_two measurable_const]
    simp only [one_mul, lintegral_Ioo_sin Real.pi_pos.le le_rfl, Real.cos_pi, setLIntegral_const,
      Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- The area of a cap of `𝕊²` is `2π(1 - cos r)`. -/
theorem surface_two_real_cap (z : Sph 2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ Real.pi) :
    (surface 2).real (cap z r) = 2 * Real.pi * (1 - Real.cos r) := by
  have hm : ∀ z : Sph 2, MeasurableSet (cap z r) := fun z ↦ (isOpen_cap z r).measurableSet
  have h : surface 2 (cap northPole r) = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
    have hin : ∀ φ : ℝ, ∫⁻ θ in Ioo 0 Real.pi,
        (cap northPole r).indicator 1 (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) =
          ENNReal.ofReal (1 - Real.cos r) := by
      intro φ
      have : ∫⁻ θ in Ioo 0 Real.pi,
          (cap northPole r).indicator 1 (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) =
          ∫⁻ θ in Ioo 0 Real.pi, (Iio r).indicator (fun θ ↦ ENNReal.ofReal (Real.sin θ)) θ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        have : sphPt φ θ ∈ cap northPole r ↔ θ ∈ Iio r := by
          change geoDist northPole (sphPt φ θ) < r ↔ θ < r
          rw [geoDist_northPole_sphPt φ hθ.1.le hθ.2.le]
        by_cases hθr : θ ∈ Iio r
        · simp only [indicator_of_mem hθr, indicator_of_mem (this.2 hθr), Pi.one_apply, one_mul]
        · simp only [indicator_of_notMem hθr, indicator_of_notMem (mt this.1 hθr), zero_mul]
      rw [this, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioo_inter_Iio,
        min_eq_right h1, lintegral_Ioo_sin h0 h1]
    rw [← lintegral_indicator_one (hm _),
      lintegral_surface_two (measurable_one.indicator (hm _))]
    simp only [hin, setLIntegral_const, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by linarith [Real.cos_le_one r])]
    congr 1
    ring
  have hN : (surface 2).real (cap northPole r) = 2 * Real.pi * (1 - Real.cos r) := by
    rw [measureReal_def, h, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (by linarith [Real.cos_le_one r])
  have := normSurface_cap_eq z northPole r
  rw [normSurface_real_eq, normSurface_real_eq,
    div_left_inj₀ (surface_real_univ_pos 2).ne'] at this
  rw [this, hN]

end FeketeSphere
