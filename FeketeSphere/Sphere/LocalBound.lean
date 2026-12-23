/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Sphere.Peak
public import FeketeSphere.Sphere.Surface

/-!
# A weighted sub-mean value property for polynomials on the sphere

If `J ∈ Π_L` peaks at `u`, then the maximum of `|Q J|` is controlled by an average of `|Q|^p` around
`u` (`FeketeSphere.exists_peak_mul_le`), for every doubling measure. The proof uses Bernstein's
inequality near a maximum of `|Q J|`. In this project the measure is `σ`.

## Implementation notes

* One multiplies by `|J|` instead of dividing by it, so neither the non-vanishing of `J` near the
  maximum nor the case `QJ = 0` has to be treated.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial

namespace FeketeSphere

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- Surface measures of balls of the same radius `δ ≤ 2` are comparable. -/
theorem exists_surface_ball_comparable (hd : 1 ≤ d) : ∃ K : ℝ≥0,
    ∀ (u v : Sph d) (δ : ℝ), 0 < δ → δ ≤ 2 →
      surface d (ball u δ) ≠ 0 ∧ surface d (ball u δ) ≤ K * surface d (ball v δ) := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  refine ⟨C / c, fun u v δ hδ hδ2 ↦ ?_⟩
  have hδd : ENNReal.ofReal (δ ^ d) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨?_, ?_⟩
  · intro h0
    have := (h u δ hδ hδ2).1
    rw [h0] at this
    exact mul_ne_zero hc' hδd (le_antisymm this zero_le)
  · calc surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d) := (h u δ hδ hδ2).2
      _ = ((C / c : ℝ≥0) : ℝ≥0∞) * (c * ENNReal.ofReal (δ ^ d)) := by
          rw [← mul_assoc, ENNReal.coe_div hc.ne', ENNReal.div_mul_cancel hc' ENNReal.coe_ne_top]
      _ ≤ ((C / c : ℝ≥0) : ℝ≥0∞) * surface d (ball v δ) := by
          gcongr
          exact (h v δ hδ hδ2).1

/-- The scale `1 / L`, `L ≥ 1`, is a radius between `0` and `2`. -/
theorem one_div_natCast_pos_le {L : ℕ} (hL : 1 ≤ L) :
    (0 : ℝ) < 1 / L ∧ (1 : ℝ) / L ≤ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The distance at the scale `1 / L`. -/
theorem dist_div_one_div (u v : Sph d) (L : ℕ) : dist u v / (1 / L) = L * dist u v := by
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-- The integral of the polynomial kernel against a doubling measure. -/
theorem exists_lintegral_kernel_le (D : ℝ≥0) : ∃ (m₀ : ℕ) (A : ℝ≥0),
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ m : ℕ, m₀ ≤ m →
      ∀ (v : Sph d) (s : ℝ), 0 < s →
        ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) ∂μ ≤ A * μ (ball v s) := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 * (D : ℝ)) one_lt_two
  refine ⟨m₀, 1 + 2 * D, fun μ _ h m hm v s hs ↦ ?_⟩
  have hq : 2 * (D : ℝ≥0∞) ≤ 2 ^ (m₀ : ℝ) := by
    rw [ENNReal.rpow_natCast]
    have : 2 * D ≤ (2 : ℝ≥0) ^ m₀ := by exact_mod_cast hm₀.le
    exact_mod_cast this
  have hint := AnalysisToolkit.lintegral_one_add_dist_div_rpow_le μ v (ρ := s) (m := m₀)
    (B := μ (ball v s)) (q := D) hs (Nat.cast_nonneg _) hq fun k ↦ by
      rw [mul_comm (μ (ball v s))]
      exact h.measure_ball_le v k le_rfl
  have hpt : ∀ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) ≤
      ENNReal.ofReal ((1 + dist v u / s) ^ (-(m₀ : ℝ))) := by
    intro u
    rw [dist_comm v u]
    have h1 : 1 ≤ 1 + dist u v / s := le_add_of_nonneg_right (by positivity)
    rw [Real.rpow_neg (zero_le_one.trans h1), Real.rpow_natCast]
    gcongr
  refine (lintegral_mono hpt).trans (hint.trans_eq ?_)
  rw [mul_comm]
  push_cast
  rfl

/-- The pointwise estimate on the ball of radius `1/(72 L)` around a maximum `w` of `|Q J|`, where
`|J|` decays away from `u`: there `|Q J|` is at least half its maximum, by Bernstein's
inequality. -/
private theorem rpow_norm_mul_le_of_mem_ball (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {m m₁ M : ℕ}
    (hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p) {CJ : ℝ} (hCJ : 1 ≤ CJ) {L : ℕ} (hL : 1 ≤ L)
    {u v w : Sph d} {Q J : C(Sph d, ℂ)} (hPmem : Q * J ∈ polySpace d (L + L))
    (hw : ‖(Q * J) w‖ = ‖Q * J‖) (hJv : ‖J v‖ * (1 + L * dist u v) ^ M ≤ CJ)
    (hv : v ∈ ball w (1 / (72 * L))) :
    ‖Q * J‖ ^ p * (1 + L * dist u w) ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hCJ0 : 0 < 2 * CJ := by linarith
  set P := Q * J with hP
  set S := ‖P‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  set a : ℝ := 1 / (72 * L) with ha
  set y := 1 + L * dist u w with hy
  have hvw : dist v w < a := mem_ball.1 hv
  have hLa : L * a = 1 / 72 := by rw [ha]; field_simp
  have hLvw : L * dist v w ≤ 1 / 72 :=
    hLa ▸ mul_le_mul_of_nonneg_left hvw.le hL0.le
  have hPv : S / 2 ≤ ‖P v‖ := by
    have h1 := norm_sub_le_of_mem_polySpace hd hPmem w v
    rw [← hS, dist_comm] at h1
    push_cast at h1
    have h2 : 18 * ((L : ℝ) + L) * S * dist v w ≤ S / 2 := by
      have : 18 * ((L : ℝ) + L) * S * dist v w = 36 * S * (L * dist v w) := by ring
      rw [this]
      nlinarith
    have h3 := norm_sub_norm_le (P w) (P v)
    rw [hw] at h3
    linarith
  set x := 1 + L * dist u v with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hyx : y ≤ 2 * x := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle u v w) hL0.le
    have : (0 : ℝ) ≤ L * dist u v := by positivity
    rw [hy, hx]
    linarith
  have h4 : S / 2 * x ^ M ≤ CJ * ‖Q v‖ := by
    calc S / 2 * x ^ M ≤ ‖P v‖ * x ^ M := by gcongr
      _ = ‖Q v‖ * (‖J v‖ * x ^ M) := by rw [hP, mul_apply, norm_mul, mul_assoc]
      _ ≤ ‖Q v‖ * CJ := by gcongr
      _ = CJ * ‖Q v‖ := mul_comm _ _
  have h5 : S * x ^ M ≤ 2 * CJ * ‖Q v‖ := by linarith
  have h6 : S ^ p * x ^ (m + m₁) ≤ (2 * CJ) ^ p * ‖Q v‖ ^ p := by
    have h7 : x ^ (m + m₁) ≤ (x ^ M) ^ p := by
      rw [← Real.rpow_natCast x (m + m₁), ← Real.rpow_natCast x M, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hMp
    calc S ^ p * x ^ (m + m₁) ≤ S ^ p * (x ^ M) ^ p := by gcongr
      _ = (S * x ^ M) ^ p := (Real.mul_rpow hS0 (by positivity)).symm
      _ ≤ (2 * CJ * ‖Q v‖) ^ p := Real.rpow_le_rpow (by positivity) h5 hp.le
      _ = (2 * CJ) ^ p * ‖Q v‖ ^ p := Real.mul_rpow hCJ0.le (norm_nonneg _)
  have h8 : S ^ p * x ^ m₁ ≤ (2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add,
      add_comm m₁]
    exact h6
  calc S ^ p * y ^ m₁ ≤ S ^ p * (2 * x) ^ m₁ := by gcongr
    _ = 2 ^ m₁ * (S ^ p * x ^ m₁) := by rw [mul_pow]; ring
    _ ≤ 2 ^ m₁ * ((2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹)) := by gcongr
    _ = _ := by ring

/-- A weighted sub-mean value property, for any doubling measure: if `J ∈ Π_L` peaks at `u`, then
the maximum of `|Q J|` is controlled by an average of `|Q|^p` around `u`. -/
theorem exists_peak_mul_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ u : Sph d, ∃ J ∈ polySpace d L, J u = 1 ∧ ‖J‖ ≤ 1 ∧ ∀ Q ∈ polySpace d L,
        ‖Q * J‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ := by
  obtain ⟨m₁, A₁, hμ⟩ := exists_measure_ball_le_pow_dist (X := Sph d) D
  set M : ℕ := ⌈((m + m₁ : ℕ) : ℝ) / p⌉₊
  have hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p := by
    rw [← div_le_iff₀ hp]
    exact Nat.le_ceil _
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_peak hd M
  set B : ℝ≥0 := Real.toNNReal ((2 * CJ) ^ p) with hB
  refine ⟨A₁ * D ^ 7 * 2 ^ m₁ * B, fun μ _ h L hL u ↦ ?_⟩
  obtain ⟨J, hJ, hJu, hJ1, -, hJdec⟩ := hpeak L u
  refine ⟨J, hJ, hJu, hJ1, fun Q hQ ↦ ?_⟩
  obtain ⟨hs, -⟩ := one_div_natCast_pos_le hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set P := Q * J
  have hPmem : P ∈ polySpace d (L + L) := mul_mem_polySpace hQ hJ
  obtain ⟨w, hw⟩ := exists_norm_eq P
  set S := ‖P‖
  set a : ℝ := 1 / (72 * L) with ha
  set y := 1 + L * dist u w
  have hpt : ∀ v ∈ ball w a, S ^ p * y ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
    intro v hv
    refine rpow_norm_mul_le_of_mem_ball hd hp hMp hCJ hL hPmem hw ?_ hv
    have := hJdec v
    rwa [dist_comm] at this
  have hPe : ‖P‖ₑ ^ p = ENNReal.ofReal (S ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  set I := ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ
  have hE : ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a) ≤ (B * 2 ^ m₁ : ℝ≥0) * I := by
    have hBe : ((B * 2 ^ m₁ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, hB]
      push_cast
      rfl
    rw [← setLIntegral_const, hBe]
    calc ∫⁻ _ in ball w a, ENNReal.ofReal (S ^ p * y ^ m₁) ∂μ
        ≤ ∫⁻ v in ball w a, ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) *
            (‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹)) ∂μ := by
          refine setLIntegral_mono' measurableSet_ball fun v hv ↦ ?_
          rw [← ofReal_norm (Q v), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt v hv)
      _ ≤ ∫⁻ v, ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) *
            (‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hball : μ (ball u (1 / L)) ≤ A₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 7 * μ (ball w a)) := by
    have h1 := hμ μ h u w (1 / L) hs
    rw [dist_div_one_div] at h1
    refine h1.trans ?_
    gcongr
    refine h.measure_ball_le w 7 ?_
    rw [ha, mul_one_div, div_le_div_iff₀ hL0 (by positivity)]
    nlinarith
  calc ‖P‖ₑ ^ p * μ (ball u (1 / L))
      ≤ ENNReal.ofReal (S ^ p) *
          (A₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 7 * μ (ball w a))) := by
        rw [hPe]
        gcongr
    _ = (A₁ * D ^ 7) * (ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ (A₁ * D ^ 7) * ((B * 2 ^ m₁ : ℝ≥0) * I) := by gcongr
    _ = _ := by
        push_cast
        ring

/-- A zonal polynomial of degree at most `L` with `G(1) = 1` and `0 ≤ G ≤ 1` is at least `1/2` on
the ball of radius `1/(36 L)` around its pole. -/
theorem half_le_eval_zonal (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {G : ℝ[X]}
    (hG : G.natDegree ≤ L) (hG1 : G.eval 1 = 1)
    (hG01 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) {u v : Sph d}
    (hv : dist u v ≤ 1 / (36 * L)) :
    (1 : ℝ) / 2 ≤ G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) := by
  obtain ⟨Z, hZ, hZu⟩ := exists_zonal_mem_polySpace u hG
  have hZ1 : ‖Z‖ ≤ 1 := by
    refine (Z.norm_le zero_le_one).2 fun w ↦ ?_
    have hw := hG01 (inner ℝ (w : 𝔼 d) (u : 𝔼 d))
      (real_inner_mem_Icc_of_norm_eq_one (norm_eq_of_mem_sphere w) (norm_eq_of_mem_sphere u))
    rw [hZu, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact hw.2
  have h1 := norm_sub_le_of_mem_polySpace hd hZ u v
  have h2 : 18 * (L : ℝ) * ‖Z‖ * dist u v ≤ 1 / 2 := by
    calc 18 * (L : ℝ) * ‖Z‖ * dist u v ≤ 18 * L * 1 * (1 / (36 * L)) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  rw [hZu, hZu, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, hG1,
    ← Complex.ofReal_sub, Complex.norm_real, real_inner_comm] at h1
  have h3 := (le_abs_self _).trans (h1.trans h2)
  linarith

end FeketeSphere
