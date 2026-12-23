/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Separated
public import AnalysisToolkit.Measures.DoublingIntegrals

/-!
# The square of the Jacobi polynomial (M06)

Estimate (3) of J. Marzo and J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*,
`∫ |P_n^{(d/2, d/2-1)}(⟨u, v⟩)|² dσ(u) ≃ 1`, and the auxiliary polynomial `p = (P_n / P_n(1))²`,
which has `p(1) = 1` and `∫ p(⟨u, v⟩) dσ(u) ≤ C / (n + 1)^d`. The upper bound of (3) comes from a
pointwise bound with the weights of the two poles (near a pole `|P_n| ≤ P_n(1)`, elsewhere Szegő's
estimate) and a kernel integral; the lower bound from the values of `P_n` near the pole.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped Polynomial ENNReal NNReal

namespace FeketeSphere

variable {d : ℕ}

/-- `(n^{d/2})² = n^d`. -/
private theorem rpow_half_sq (n d : ℕ) : ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (n : ℝ) ^ d := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

/-- The auxiliary polynomial `p = (P_n / P_n(1))²` of the proof of Theorem 2.1, normalized with
`p(1) = 1`. -/
def peakPoly (d n : ℕ) : ℝ[X] :=
  (Polynomial.C ((jacobiPoly d n).eval 1)⁻¹ * jacobiPoly d n) ^ 2

/-- `p(x) = (P_n(x) / P_n(1))²`. -/
private theorem eval_peakPoly (d n : ℕ) (x : ℝ) :
    (peakPoly d n).eval x = (((jacobiPoly d n).eval 1)⁻¹ * (jacobiPoly d n).eval x) ^ 2 := by
  simp [peakPoly]

/-- The polynomial `p` has degree at most `2n`. -/
theorem natDegree_peakPoly_le (d n : ℕ) : (peakPoly d n).natDegree ≤ 2 * n :=
  Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le d n)))

/-- `p(1) = 1`. -/
theorem eval_one_peakPoly (d n : ℕ) : (peakPoly d n).eval 1 = 1 := by
  rw [eval_peakPoly, inv_mul_cancel₀ (eval_one_jacobiPoly_pos d n).ne', one_pow]

/-- `p` is nonnegative on `ℝ`. -/
theorem eval_peakPoly_nonneg (d n : ℕ) (x : ℝ) : 0 ≤ (peakPoly d n).eval x := by
  rw [eval_peakPoly]
  positivity

/-- `p ≤ 1` on `[-1, 1]`. -/
theorem eval_peakPoly_le_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (peakPoly d n).eval x ≤ 1 := by
  have hP := eval_one_jacobiPoly_pos d n
  rw [eval_peakPoly, sq_le_one_iff_abs_le_one, abs_mul, abs_inv, abs_of_pos hP,
    inv_mul_le_one₀ hP]
  exact abs_eval_jacobiPoly_le_eval_one hd n hx

/-- `P_n(1)² ≥ c n^d` for `n ≥ 1`. -/
private theorem exists_le_sq_eval_one_jacobiPoly (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ d ≤ (jacobiPoly d n).eval 1 ^ 2 := by
  obtain ⟨c₁, C₁, hc₁, h1⟩ := exists_eval_one_jacobiPoly_bounds d
  refine ⟨c₁ ^ 2, pow_pos hc₁ 2, fun n hn ↦ ?_⟩
  have h := pow_le_pow_left₀ (by positivity) (h1 n hn).1 2
  rwa [mul_pow, rpow_half_sq] at h

/-- A continuous function on the sphere is integrable for every finite measure. -/
theorem integrable_of_continuous_sph {E : Type*} [NormedAddCommGroup E] {μ : Measure (Sph d)}
    [IsFiniteMeasure μ] {f : Sph d → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The kernel with exponent `d + 1` has integral of order `n^{-d}`. -/
private theorem exists_integral_kernel_le (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧
    ∀ (v : Sph d) (n : ℕ), 1 ≤ n →
      ∫ u, ((1 + n * dist v u) ^ (d + 1))⁻¹ ∂(surface d) ≤ K * ((n : ℝ) ^ d)⁻¹ := by
  obtain ⟨K, hK⟩ := exists_surface_ball_le hd
  set K' : ℝ≥0 := K * (1 + 2 * 2 ^ d)
  refine ⟨K' + 1, by positivity, fun v n hn ↦ ?_⟩
  have hn' : (0 : ℝ) < 1 / n := by positivity
  have h := AnalysisToolkit.lintegral_one_add_dist_div_rpow_le (surface d) v (ρ := 1 / n)
    (m := (d : ℝ) + 1) (B := K * ENNReal.ofReal ((1 / (n : ℝ)) ^ d)) (q := 2 ^ d) hn'
    (by positivity) (by
      rw [ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_natCast, ENNReal.rpow_one,
        mul_comm]) fun k ↦ by
      refine (hK v _ (by positivity)).trans_eq ?_
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm (ENNReal.ofReal _)
        (ENNReal.ofReal _), ← pow_mul, mul_comm k d, pow_mul]
      congr 2
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
      norm_num
  have hf : ∀ u : Sph d, (1 + dist v u / (1 / n)) ^ (-((d : ℝ) + 1)) =
      ((1 + n * dist v u) ^ (d + 1))⁻¹ := fun u ↦ by
    rw [Real.rpow_neg (by positivity), ← Nat.cast_add_one, Real.rpow_natCast, div_div_eq_mul_div,
      div_one, mul_comm]
  simp only [hf] at h
  have hint : Integrable (fun u : Sph d ↦ ((1 + n * dist v u) ^ (d + 1))⁻¹) (surface d) :=
    integrable_of_continuous_sph (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ by positivity)] at h
  have h2 : (K : ℝ≥0∞) * ENNReal.ofReal ((1 / (n : ℝ)) ^ d) * (1 + 2 * 2 ^ d) =
      ENNReal.ofReal (K' * ((n : ℝ) ^ d)⁻¹) := by
    rw [ENNReal.ofReal_mul K'.coe_nonneg, ENNReal.ofReal_coe_nnreal, one_div, inv_pow]
    simp only [K', ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
    ring
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans_eq ?_)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact h2

/-- `sin(θ/2) cos(θ/2) ≥ min(θ, π - θ) / π` on `[0, π]`. -/
private theorem min_div_pi_le_sin_half_mul_cos_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    min θ (Real.pi - θ) / Real.pi ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := by
  set m := min θ (Real.pi - θ) with hm
  have hm0 : 0 ≤ m := le_min hθ0 (by linarith)
  have hsin : Real.sin m = Real.sin θ := by
    rcases min_choice θ (Real.pi - θ) with h' | h' <;> rw [hm, h']
    exact Real.sin_pi_sub θ
  have hJ := Real.mul_le_sin hm0 (show m ≤ Real.pi / 2 by
    have h₁ : m ≤ θ := min_le_left _ _
    have h₂ : m ≤ Real.pi - θ := min_le_right _ _
    linarith)
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  rw [hsin, h2, div_mul_eq_mul_div] at hJ
  have : 2 * m / Real.pi = 2 * (m / Real.pi) := by ring
  linarith

/-- The bound of `P_n(cos θ)²` away from the poles, from Szegő's estimate. -/
private theorem sq_jacobiPoly_cos_mul_le_of_szego {n : ℕ} (hn' : (0 : ℝ) < n) {c C₀ : ℝ}
    (hc : 0 < c)
    (hS : ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi - c / n → |(jacobiPoly d n).eval (Real.cos θ)| ≤
      C₀ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) *
        Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2)))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hcase : c ≤ n * min θ (Real.pi - θ)) :
    (jacobiPoly d n).eval (Real.cos θ) ^ 2 * (1 + n * min θ (Real.pi - θ)) ^ (d + 1) ≤
      C₀ ^ 2 * Real.pi ^ (d + 1) * (1 + c⁻¹) ^ (d + 1) * (n : ℝ) ^ d := by
  have hsk := min_div_pi_le_sin_half_mul_cos_half hθ0 hθπ
  set m := min θ (Real.pi - θ)
  have hcm : c / n ≤ m := (div_le_iff₀' hn').2 hcase
  have hcθ : c / n ≤ θ := hcm.trans (min_le_left _ _)
  have hcθ' : θ ≤ Real.pi - c / n := by
    have := hcm.trans (min_le_right _ _)
    linarith
  have hcn : 0 < c / n := by positivity
  have hm' : 0 < m := hcn.trans_le hcm
  set sn := Real.sin (θ / 2)
  set cs := Real.cos (θ / 2)
  have hs : 0 < sn := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk : 0 < cs := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hP : |(jacobiPoly d n).eval (Real.cos θ)| ≤
      |C₀| * (n : ℝ) ^ (-(1 / 2) : ℝ) * (sn * cs) ^ (-(((d : ℝ) + 1) / 2)) := by
    refine (hS θ hcθ hcθ').trans ?_
    rw [Real.mul_rpow hs.le hk.le, ← mul_assoc]
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hk.le _) (by positivity)
    · gcongr
      exact le_abs_self _
    · exact Real.rpow_le_rpow_of_exponent_ge hk (Real.cos_le_one _) (by linarith)
  have e1 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_neg_one]
    norm_num
  have e2 : ((sn * cs) ^ (-(((d : ℝ) + 1) / 2))) ^ 2 = ((sn * cs) ^ (d + 1))⁻¹ := by
    have h0 : 0 ≤ sn * cs := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_natCast (sn * cs) (d + 1),
      ← Real.rpow_neg h0]
    congr 1
    push_cast
    ring
  have hP2 := pow_le_pow_left₀ (abs_nonneg _) hP 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs, e1, e2] at hP2
  have hnm : 1 + n * m ≤ (1 + c⁻¹) * (n * m) := by
    have : 1 ≤ c⁻¹ * (n * m) := (le_inv_mul_iff₀ hc).2 (by linarith)
    linarith
  have key : (1 + n * m) ^ (d + 1) ≤
      (1 + c⁻¹) ^ (d + 1) * Real.pi ^ (d + 1) * (n : ℝ) ^ (d + 1) * (sn * cs) ^ (d + 1) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (hnm.trans ?_) _
    have h3 : m ≤ Real.pi * (sn * cs) := (div_le_iff₀' Real.pi_pos).1 hsk
    calc (1 + c⁻¹) * (n * m) ≤ (1 + c⁻¹) * (n * (Real.pi * (sn * cs))) := by gcongr
      _ = _ := by ring
  have hsc : (sn * cs) ^ (d + 1) ≠ 0 := by positivity
  calc (jacobiPoly d n).eval (Real.cos θ) ^ 2 * (1 + n * m) ^ (d + 1)
      ≤ (C₀ ^ 2 * (n : ℝ)⁻¹ * ((sn * cs) ^ (d + 1))⁻¹) * ((1 + c⁻¹) ^ (d + 1) *
        Real.pi ^ (d + 1) * (n : ℝ) ^ (d + 1) * (sn * cs) ^ (d + 1)) := by gcongr
    _ = C₀ ^ 2 * Real.pi ^ (d + 1) * (1 + c⁻¹) ^ (d + 1) * (n : ℝ) ^ d := by
        rw [pow_succ (n : ℝ) d]
        field_simp

/-- Pointwise bound of `P_n(cos θ)²` with the weights of the two poles. -/
private theorem exists_sq_jacobiPoly_cos_le (hd : 1 ≤ d) : ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      (jacobiPoly d n).eval (Real.cos θ) ^ 2 ≤ A * (n : ℝ) ^ d *
        (((1 + n * θ) ^ (d + 1))⁻¹ + ((1 + n * (Real.pi - θ)) ^ (d + 1))⁻¹) := by
  obtain ⟨c, C₀, hc, hS⟩ := exists_abs_eval_cos_jacobiPoly_le hd
  obtain ⟨c₁, C₁, -, h1⟩ := exists_eval_one_jacobiPoly_bounds d
  set A : ℝ := C₁ ^ 2 * (1 + c) ^ (d + 1) + C₀ ^ 2 * Real.pi ^ (d + 1) * (1 + c⁻¹) ^ (d + 1) + 1
    with hA
  refine ⟨A, by positivity, fun n hn θ hθ0 hθπ ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set m := min θ (Real.pi - θ) with hm
  have : 0 ≤ m := le_min hθ0 (by linarith)
  suffices h : (jacobiPoly d n).eval (Real.cos θ) ^ 2 ≤
      A * (n : ℝ) ^ d * ((1 + n * m) ^ (d + 1))⁻¹ by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h₁ : 0 ≤ 1 + n * θ := by positivity
    have h₂ : 0 ≤ 1 + n * (Real.pi - θ) := by
      have : 0 ≤ Real.pi - θ := by linarith
      positivity
    rcases min_choice θ (Real.pi - θ) with h' | h' <;> rw [hm, h']
    · exact le_add_of_nonneg_right (inv_nonneg.2 (pow_nonneg h₂ _))
    · exact le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg h₁ _))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (n * m) c with hcase | hcase
  · have hP : |(jacobiPoly d n).eval (Real.cos θ)| ≤ C₁ * (n : ℝ) ^ ((d : ℝ) / 2) :=
      (abs_eval_jacobiPoly_le_eval_one hd n
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans (h1 n hn).2
    have hP2 := pow_le_pow_left₀ (abs_nonneg _) hP 2
    rw [sq_abs, mul_pow, rpow_half_sq] at hP2
    calc (jacobiPoly d n).eval (Real.cos θ) ^ 2 * (1 + n * m) ^ (d + 1)
        ≤ C₁ ^ 2 * (n : ℝ) ^ d * (1 + c) ^ (d + 1) := by gcongr
      _ = C₁ ^ 2 * (1 + c) ^ (d + 1) * (n : ℝ) ^ d := by ring
      _ ≤ A * (n : ℝ) ^ d := by
          gcongr
          rw [hA, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
  · refine (sq_jacobiPoly_cos_mul_le_of_szego hn' hc (hS n hn) hθ0 hθπ hcase).trans ?_
    gcongr
    rw [hA, add_assoc]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (by positivity))

/-- The lower bound of (3) for `n ≥ 1`. -/
private theorem exists_le_integral_sq_jacobiPoly (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ v : Sph d,
      c ≤ ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d) := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_le_sq_eval_one_jacobiPoly d
  obtain ⟨cb, Cb, hcb, hball⟩ := exists_surface_ball_bounds hd
  have hcb' : (0 : ℝ) < cb := by exact_mod_cast hcb
  refine ⟨c₁ * cb / (2 * 72 ^ d), div_pos (mul_pos hc₁ hcb') (by positivity), fun n hn v ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : Integrable
      (fun u : Sph d ↦ (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2) (surface d) :=
    integrable_of_continuous_sph (by fun_prop)
  set δ : ℝ := 1 / (72 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hδ, div_le_iff₀ (by positivity)]
    linarith
  have hmeas : cb * δ ^ d ≤ (surface d).real (ball v δ) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hball v δ hδ0 hδ2).1
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h
  have hge : ∀ u ∈ ball v δ, (jacobiPoly d n).eval 1 ^ 2 * (1 / 2) ≤
      (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 := by
    intro u hu
    have hdist : dist v u ≤ 1 / (36 * ((2 * n : ℕ) : ℝ)) := by
      rw [dist_comm]
      refine (mem_ball.1 hu).le.trans_eq ?_
      rw [hδ]
      push_cast
      ring
    have h := half_le_eval_zonal hd (L := 2 * n) (by omega) (natDegree_peakPoly_le d n)
      (eval_one_peakPoly d n)
      (fun x hx ↦ ⟨eval_peakPoly_nonneg d n x, eval_peakPoly_le_one hd n hx⟩)
      hdist
    have hP := eval_one_jacobiPoly_pos d n
    rw [eval_peakPoly, real_inner_comm, mul_pow, inv_pow,
      le_inv_mul_iff₀ (by positivity)] at h
    exact h
  have hP1 := h1 n hn
  calc c₁ * cb / (2 * 72 ^ d) = c₁ * (n : ℝ) ^ d * (1 / 2) * (cb * δ ^ d) := by
        rw [hδ, div_pow, one_pow, mul_pow]
        field_simp
    _ ≤ (jacobiPoly d n).eval 1 ^ 2 * (1 / 2) * (surface d).real (ball v δ) := by gcongr
    _ = ∫ _ in ball v δ, (jacobiPoly d n).eval 1 ^ 2 * (1 / 2) ∂(surface d) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ u in ball v δ,
          (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d) :=
        setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
          measurableSet_ball hge
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun u ↦ sq_nonneg _)

/-- The upper bound of (3) for `n ≥ 1`. -/
private theorem exists_integral_sq_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ v : Sph d,
      ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d) ≤ C := by
  obtain ⟨K, hK, hker⟩ := exists_integral_kernel_le hd
  obtain ⟨A, hA, hpt⟩ := exists_sq_jacobiPoly_cos_le hd
  refine ⟨2 * A * K, by positivity, fun n hn v ↦ ?_⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : Integrable
      (fun u : Sph d ↦ (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2) (surface d) :=
    integrable_of_continuous_sph (by fun_prop)
  have hk : ∀ w : Sph d,
      Integrable (fun u : Sph d ↦ ((1 + n * dist w u) ^ (d + 1))⁻¹) (surface d) :=
    fun w ↦ integrable_of_continuous_sph (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity)
  have hle : ∀ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ≤
      A * (n : ℝ) ^ d * (((1 + n * dist v u) ^ (d + 1))⁻¹ +
        ((1 + n * dist (-v) u) ^ (d + 1))⁻¹) := by
    intro u
    have hneg : geoDist u (-v) = Real.pi - geoDist u v := by
      simp [geoDist, Real.arccos_neg]
    have h₁ : dist v u ≤ geoDist u v := by
      rw [dist_comm]
      exact dist_le_geoDist u v
    have h₂ : dist (-v) u ≤ Real.pi - geoDist u v := by
      rw [dist_comm, ← hneg]
      exact dist_le_geoDist u (-v)
    rw [← cos_geoDist]
    refine (hpt n hn _ (geoDist_nonneg u v) (Real.arccos_le_pi _)).trans ?_
    gcongr
  refine (integral_mono hint (((hk v).add (hk (-v))).const_mul _) hle).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (show _ ≤ K * ((n : ℝ) ^ d)⁻¹ + K * ((n : ℝ) ^ d)⁻¹ by
    simp only [Pi.add_apply]
    rw [integral_add (hk v) (hk (-v))]
    exact add_le_add (hker v n hn) (hker (-v) n hn)) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **Estimate (3).** -/
theorem exists_integral_sq_jacobiPoly (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) (v : Sph d),
      c ≤ ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d) ∧
      ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d) ≤ C := by
  obtain ⟨c, hc, hlow⟩ := exists_le_integral_sq_jacobiPoly hd
  obtain ⟨C, -, hup⟩ := exists_integral_sq_jacobiPoly_le hd
  have hσ := surface_real_univ_pos d
  refine ⟨min ((surface d).real univ) c, max ((surface d).real univ) C, lt_min hσ hc,
    lt_max_of_lt_left hσ, fun n v ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : jacobiPoly d 0 = 1 := by simp [jacobiPoly]
    simp only [h0, Polynomial.eval_one, one_pow, integral_const, smul_eq_mul, mul_one]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  exact ⟨(min_le_right _ _).trans (hlow n hn v), (hup n hn v).trans (le_max_right _ _)⟩

/-- `∫ p(⟨u, v⟩) dσ(u) ≲ n^{-d}`. -/
theorem exists_integral_peakPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : Sph d),
    ∫ u : Sph d, (peakPoly d n).eval (inner ℝ u.val v.val) ∂(surface d) ≤
      C / ((n : ℝ) + 1) ^ d := by
  obtain ⟨c, C, -, hC, h⟩ := exists_integral_sq_jacobiPoly hd
  obtain ⟨c₁, hc₁, h1⟩ := exists_le_sq_eval_one_jacobiPoly d
  have hσ := surface_real_univ_pos d
  refine ⟨(surface d).real univ + C * 2 ^ d / c₁, by positivity, fun n v ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : peakPoly d 0 = 1 := by simp [peakPoly, jacobiPoly]
    simp only [h0, Polynomial.eval_one, integral_const, smul_eq_mul, mul_one, Nat.cast_zero,
      zero_add, one_pow, div_one]
    exact le_add_of_nonneg_right (by positivity)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < n := by positivity
  have hP1 := h1 n hn
  have hpk : ∀ x, (peakPoly d n).eval x =
      ((jacobiPoly d n).eval 1 ^ 2)⁻¹ * (jacobiPoly d n).eval x ^ 2 := fun x ↦ by
    rw [eval_peakPoly, mul_pow, inv_pow]
  simp only [hpk]
  rw [integral_const_mul]
  have h2 : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    gcongr
    linarith
  calc ((jacobiPoly d n).eval 1 ^ 2)⁻¹ *
        ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ u.val v.val) ^ 2 ∂(surface d)
      ≤ (c₁ * (n : ℝ) ^ d)⁻¹ * C := by
        refine mul_le_mul (inv_anti₀ (by positivity) hP1) (h n v).2
          (integral_nonneg fun u ↦ sq_nonneg _) (by positivity)
    _ ≤ (C * 2 ^ d / c₁) / ((n : ℝ) + 1) ^ d := by
        rw [le_div_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        field_simp
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left hσ.le

end FeketeSphere
