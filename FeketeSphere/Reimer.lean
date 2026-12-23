/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Fekete
public import FeketeSphere.Separated

/-!
# Separation of Fekete points (M05)

Reimer's bound `π / (2L) ≤ d(z_i, z_j)` for two different points of a set of Fekete points of
degree `L ≥ 1`, quoted by J. Marzo and J. Ortega-Cerdà, *Equidistribution of the Fekete points on
the sphere* (p. 516).

It follows from the inequality of Bernstein and Szegő `f'² + L² f² ≤ L² M²` for real trigonometric
polynomials `f` of degree `L` with `|f| ≤ M` (M. Riesz), applied to the Lagrange polynomial `ℓ_i`
along the great circle through `z_i` and `z_j`. The inequality is deduced from
`|q'(z)| + |N q(z) - z q'(z)| ≤ N M` on the unit circle, for polynomials `q` of degree `N`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped Polynomial Topology

namespace FeketeSphere

variable {d L n : ℕ}

/-- If `P` has degree at most `N` and no zeros in the closed unit disc, then
`Re (z P'(z) / P(z)) ≤ N / 2` on the unit circle. -/
private theorem re_mul_derivative_div_le {N : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ N)
    (hroot : ∀ w : ℂ, ‖w‖ ≤ 1 → P.eval w ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    (z * (P.derivative.eval z / P.eval z)).re ≤ N / 2 := by
  have hsum := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero (hroot z hz.le)
  rw [hsum, ← Multiset.sum_map_mul_left]
  have h1 : (Multiset.map (fun a ↦ z * (1 / (z - a))) P.roots).sum.re =
      (Multiset.map (fun a ↦ (z * (1 / (z - a))).re) P.roots).sum := by
    have := map_multiset_sum Complex.reCLM (Multiset.map (fun a ↦ z * (1 / (z - a))) P.roots)
    rw [Multiset.map_map] at this
    exact this
  rw [h1]
  have h2 : (Multiset.map (fun a ↦ (z * (1 / (z - a))).re) P.roots).sum ≤
      Multiset.card (Multiset.map (fun a ↦ (z * (1 / (z - a))).re) P.roots) • (1 / 2 : ℝ) := by
    refine Multiset.sum_le_card_nsmul _ _ fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have ha1 : 1 < ‖a‖ := by
      by_contra h
      exact hroot a (not_lt.1 h) (Polynomial.isRoot_of_mem_roots ha)
    have hne : z - a ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, hz] at ha1
      exact lt_irrefl _ ha1
    have hs1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
    have hs2 : 1 < a.re * a.re + a.im * a.im := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
      exact one_lt_pow₀ ha1 two_ne_zero
    have hpos : 0 < Complex.normSq (z - a) := Complex.normSq_pos.2 hne
    rw [mul_one_div, Complex.div_re, ← add_div, div_le_iff₀ hpos, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    nlinarith
  refine h2.trans ?_
  rw [Multiset.card_map, nsmul_eq_mul]
  have h3 : (Multiset.card P.roots : ℝ) ≤ N := by exact_mod_cast (P.card_roots').trans hP
  linarith

/-- If `q` has degree at most `N`, `|q| ≤ M` on the closed unit disc and `|β| > M`, then
`|q'(z)| ≤ |N q(z) - z q'(z) - N β|` on the unit circle. -/
private theorem norm_eval_derivative_le_norm_sub {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖q.eval w‖ ≤ M) {β : ℂ} (hβ : M < ‖β‖) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ‖q.derivative.eval z‖ ≤ ‖N * q.eval z - z * q.derivative.eval z - N * β‖ := by
  set P : ℂ[X] := q - .C β with hP
  have hroot : ∀ w : ℂ, ‖w‖ ≤ 1 → P.eval w ≠ 0 := by
    intro w hw h0
    have : q.eval w = β := by simpa [hP, sub_eq_zero] using h0
    have h1 := hdisc w hw
    rw [this] at h1
    linarith
  have hPz := hroot z hz.le
  have hderiv : P.derivative = q.derivative := by simp [hP]
  have hdeg : P.natDegree ≤ N := (Polynomial.natDegree_sub_le _ _).trans (by simpa using hq)
  set w : ℂ := z * (P.derivative.eval z / P.eval z) with hw
  have hwN : ‖w‖ ≤ ‖(N : ℂ) - w‖ := by
    have hre : w.re ≤ N / 2 := re_mul_derivative_div_le hdeg hroot hz
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im]
    nlinarith [mul_nonneg hN (show (0 : ℝ) ≤ N - 2 * w.re by linarith)]
  have e1 : w * P.eval z = z * q.derivative.eval z := by rw [hw, ← hderiv]; field_simp
  have e2 : ((N : ℂ) - w) * P.eval z =
      N * q.eval z - z * q.derivative.eval z - N * β := by
    rw [sub_mul, e1, hP, Polynomial.eval_sub, Polynomial.eval_C]
    ring
  calc ‖q.derivative.eval z‖ = ‖w * P.eval z‖ := by rw [e1, norm_mul, hz, one_mul]
    _ ≤ ‖((N : ℂ) - w) * P.eval z‖ := by rw [norm_mul, norm_mul ((N : ℂ) - w)]; gcongr
    _ = _ := by rw [e2]

/-- If a polynomial `q` of degree at most `N` is bounded by `M` on the unit circle, then
`|q'(z)| + |N q(z) - z q'(z)| ≤ N M` there. -/
theorem norm_eval_derivative_add_le {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖q.derivative.eval z‖ + ‖N * q.eval z - z * q.derivative.eval z‖ ≤ N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  set X : ℂ := N * q.eval z - z * q.derivative.eval z with hX
  have key : ∀ β : ℂ, M < ‖β‖ → ‖q.derivative.eval z‖ ≤ ‖X - N * β‖ := fun β hβ ↦
    norm_eval_derivative_le_norm_sub hq (fun _ ↦ norm_eval_le_of_norm_le_one hM) hβ hz
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hX, Polynomial.derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- choose `β` of modulus `M + ε` in the direction of `X`
  have hall : ∀ ε : ℝ, 0 < ε → ‖q.derivative.eval z‖ + ‖X‖ ≤ N * (M + ε) := by
    intro ε hε
    by_cases hc : ‖X‖ ≤ N * (M + ε)
    · obtain ⟨e, he, heX⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ X = ‖X‖ * e := by
        by_cases h0 : X = 0
        · exact ⟨1, by simp, by simp [h0]⟩
        · have h0' : (‖X‖ : ℂ) ≠ 0 := by simpa using h0
          exact ⟨X / ‖X‖, by rw [norm_div]; simp [h0], by field_simp⟩
      have h := key ((M + ε : ℝ) * e) (by
        rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith)
      have h2 : X - N * (((M + ε : ℝ) : ℂ) * e) = ((‖X‖ - N * (M + ε) : ℝ) : ℂ) * e := by
        conv_lhs => rw [heX]
        push_cast; ring
      rw [h2, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos] at h <;>
        linarith
    · exfalso
      push Not at hc
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h := key (X / N) (by
        rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hN']; nlinarith)
      rw [mul_div_cancel₀ _ hNc, sub_self, norm_zero] at h
      have h0 : q.derivative.eval z = 0 := by simpa using le_antisymm h (norm_nonneg _)
      have h1 : ‖X‖ ≤ N * M := by
        rw [hX, h0, mul_zero, sub_zero, norm_mul, Complex.norm_natCast]
        gcongr
        exact hM z hz
      nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have := hall (ε / N) (by positivity)
  rwa [mul_add, mul_div_cancel₀ _ hN'.ne'] at this

/-- **The inequality of Bernstein and Szegő** for a real trigonometric polynomial `f` of degree at
most `L` with `|f| ≤ M`: `f'² + L² f² ≤ L² M²`. -/
theorem IsTrig.deriv_sq_add_le {f : ℝ → ℝ} (hf : IsTrig L fun t ↦ (f t : ℂ)) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (t : ℝ) : deriv f t ^ 2 + L ^ 2 * f t ^ 2 ≤ L ^ 2 * M ^ 2 := by
  have hd : Differentiable ℝ f := Complex.reCLM.differentiable.comp hf.differentiable
  obtain ⟨q, hq, hfq⟩ := hf
  have hexp : ∀ s : ℝ, ‖Complex.exp (-(L * s * Complex.I))‖ = 1 := by
    intro s
    rw [show -(L * s * Complex.I) = ((-(L * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M := by
    intro z hz
    have h := hM z.arg
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    have h2 := congrArg norm (hfq z.arg)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, hexp, one_mul, hz'] at h2
    rwa [← h2]
  set z : ℂ := Complex.exp (t * Complex.I)
  set e : ℂ := Complex.exp (-(L * t * Complex.I)) with hedef
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h4 : HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
    (hd t).hasDerivAt.ofReal_comp
  have h5 : ((deriv f t : ℝ) : ℂ) = -(L * Complex.I) * (e * q.eval z) +
      e * (q.derivative.eval z * (z * Complex.I)) :=
    h4.unique ((hasDerivAt_exp_mul_eval L q t).congr_of_eventuallyEq (Eventually.of_forall hfq))
  have hft : (f t : ℂ) = e * q.eval z := hfq t
  have a1 : e * (z * q.derivative.eval z) = L * f t - Complex.I * ((deriv f t : ℝ) : ℂ) := by
    rw [h5, hft]
    linear_combination (-(e * (L * q.eval z - z * q.derivative.eval z))) * Complex.I_sq
  have a2 : e * (((2 * L : ℕ) : ℂ) * q.eval z - z * q.derivative.eval z) =
      L * f t + Complex.I * ((deriv f t : ℝ) : ℂ) := by
    rw [mul_sub, a1]; push_cast; rw [hft]; ring
  have key := norm_eval_derivative_add_le hq hcirc hz
  have b1 : ‖q.derivative.eval z‖ = ‖(L * f t - Complex.I * ((deriv f t : ℝ) : ℂ) : ℂ)‖ := by
    rw [← a1, norm_mul, norm_mul, hedef, hexp, hz, one_mul, one_mul]
  have b2 : ‖((2 * L : ℕ) : ℂ) * q.eval z - z * q.derivative.eval z‖ =
      ‖(L * f t + Complex.I * ((deriv f t : ℝ) : ℂ) : ℂ)‖ := by
    rw [← a2, norm_mul, hedef, hexp, one_mul]
  have c1 : ‖(L * f t - Complex.I * ((deriv f t : ℝ) : ℂ) : ℂ)‖
      = √(deriv f t ^ 2 + L ^ 2 * f t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have c2 : ‖(L * f t + Complex.I * ((deriv f t : ℝ) : ℂ) : ℂ)‖
      = √(deriv f t ^ 2 + L ^ 2 * f t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [b1, b2, c1, c2] at key
  push_cast at key
  have hs := Real.sq_sqrt (show 0 ≤ deriv f t ^ 2 + L ^ 2 * f t ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (deriv f t ^ 2 + L ^ 2 * f t ^ 2)
  rw [← hs, ← mul_pow (L : ℝ) M]
  have : √(deriv f t ^ 2 + L ^ 2 * f t ^ 2) ≤ L * M := by linarith
  exact pow_le_pow_left₀ hs0 this 2

/-- **M. Riesz**: a real trigonometric polynomial of degree at most `L`, bounded by `1` and with
`f(0) = 1`, has no zeros at distance less than `π / (2L)` from `0`. -/
theorem IsTrig.pi_div_two_le_of_eq_zero {f : ℝ → ℝ} (hf : IsTrig L fun t ↦ (f t : ℂ))
    (hM : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : 0 ≤ t) (hft : f t = 0) :
    Real.pi / 2 ≤ L * t := by
  have hd : Differentiable ℝ f := Complex.reCLM.differentiable.comp hf.differentiable
  have hBS : ∀ s, |deriv f s| ≤ L * √(1 - f s ^ 2) := by
    intro s
    have h := hf.deriv_sq_add_le hM s
    have h1 : 0 ≤ 1 - f s ^ 2 := by have := abs_le.1 (hM s); nlinarith
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h1]; linarith
  have hc : ∀ c : ℝ, 0 < c → c < 1 → Real.arcsin c ≤ L * t := by
    intro c hc0 hc1
    have hlt : ∀ s, |c * f s| < 1 := fun s ↦ by
      rw [abs_mul, abs_of_pos hc0]; have := hM s; have := abs_nonneg (f s); nlinarith
    have hder : ∀ s, HasDerivAt (fun x ↦ Real.arcsin (c * f x))
        (1 / √(1 - (c * f s) ^ 2) * (c * deriv f s)) s := fun s ↦ by
      have h1 := abs_lt.1 (hlt s)
      exact (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp s
        ((hd s).hasDerivAt.const_mul c)
    have hb : ∀ s, ‖deriv (fun x ↦ Real.arcsin (c * f x)) s‖ ≤ L := fun s ↦ by
      have h1 := abs_lt.1 (hlt s)
      have hpos : 0 < 1 - (c * f s) ^ 2 := by nlinarith
      have hsq : 0 < √(1 - (c * f s) ^ 2) := Real.sqrt_pos.2 hpos
      rw [(hder s).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_mul,
        abs_of_pos hc0, one_div, inv_mul_le_iff₀ hsq]
      have h2 : √(1 - f s ^ 2) ≤ √(1 - (c * f s) ^ 2) := Real.sqrt_le_sqrt (by
        have : c ^ 2 * f s ^ 2 ≤ 1 * f s ^ 2 := by gcongr; nlinarith
        nlinarith)
      have h3 := hBS s
      have h4 : (L : ℝ) * √(1 - f s ^ 2) ≤ L * √(1 - (c * f s) ^ 2) := by gcongr
      have := abs_nonneg (deriv f s)
      nlinarith
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun s _ ↦ (hder s).differentiableAt) (fun s _ ↦ hb s) convex_univ (mem_univ t) (mem_univ 0)
    simp only [h0, hft, mul_one, mul_zero, Real.arcsin_zero, sub_zero, zero_sub, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg ht] at this
    exact (le_abs_self _).trans this
  have hlim : Tendsto Real.arcsin (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
    rw [← Real.arcsin_one]; exact Real.continuous_arcsin.continuousAt.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc' using hc c hc'.1 hc'.2

/-- The real part of a trigonometric polynomial is a trigonometric polynomial: the conjugate of
`e^{-iLt} q(e^{it})` is given by the reflected polynomial. -/
private theorem isTrig_re {F : ℝ → ℂ} (hF : IsTrig L F) : IsTrig L fun t ↦ ((F t).re : ℂ) := by
  have hconj : IsTrig L fun t ↦ starRingEnd ℂ (F t) := by
    obtain ⟨q, hq, h⟩ := hF
    refine ⟨(q.map (starRingEnd ℂ)).reflect (2 * L), ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_reflect_le).trans
        (max_le le_rfl ((Polynomial.natDegree_map_le).trans hq))
    · set z := Complex.exp (t * Complex.I) with hz
      have hz0 : z ≠ 0 := Complex.exp_ne_zero _
      have hzc : starRingEnd ℂ z = z⁻¹ := by
        rw [hz, ← Complex.exp_conj, ← Complex.exp_neg]; simp
      have h2 : ((q.map (starRingEnd ℂ)).reflect (2 * L)).eval z =
          (q.map (starRingEnd ℂ)).eval z⁻¹ * z ^ (2 * L) := by
        let _ := invertibleOfNonzero (inv_ne_zero hz0)
        have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ (2 * L)
          (q.map (starRingEnd ℂ)) ((Polynomial.natDegree_map_le).trans hq)
        rw [invOf_eq_inv, inv_inv] at this
        rw [Polynomial.eval, Polynomial.eval, ← this, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0,
          one_pow, mul_one]
      change starRingEnd ℂ (F t) = _
      rw [h t, map_mul, ← Complex.exp_conj, h2, ← hzc, Polynomial.eval_map_apply]
      rw [mul_comm (starRingEnd ℂ _) (z ^ (2 * L)), ← mul_assoc, hz, ← Complex.exp_natCast_mul,
        ← Complex.exp_add]
      congr 2
      simp only [map_neg, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
  have h := (IsTrig.const 0 (1 / 2 : ℂ)).mul (hF.add hconj)
  rw [zero_add] at h
  convert h using 1
  funext t
  simp [Complex.add_conj]

/-- **Reimer's theorem**: Fekete points of degree `L ≥ 1` are at distance at least `π / (2L)`. -/
theorem IsFekete.pi_div_le_geoDist (hd : 1 ≤ d) (hL : 1 ≤ L) {z : Fin n → Sph d}
    (h : IsFekete L z) {i j : Fin n} (hij : i ≠ j) :
    Real.pi / (2 * L) ≤ geoDist (z i) (z j) := by
  obtain ⟨l, hl, hdel, hnorm, -⟩ := h.exists_lagrange
  obtain ⟨q, hq, hql⟩ := mem_polySpace.1 (hl i)
  obtain ⟨b, hb, hbz⟩ := exists_isONPair hd (z i) (z j)
  have ht := isTrig_re (isTrig_evalSph_rot hb hq (z i))
  have hrot : rot hb (geoDist (z i) (z j)) (z i) = z j :=
    Subtype.ext (by rw [coe_rot_of_eq hb _ rfl, hbz])
  have := IsTrig.pi_div_two_le_of_eq_zero (f := fun t ↦ (evalSph d q (rot hb t (z i))).re) ht
    (fun t ↦ by
      rw [hql]
      exact (Complex.abs_re_le_norm _).trans (((l i).norm_coe_le_norm _).trans (hnorm i)))
    (by simp [rot_zero, hql, hdel]) (geoDist_nonneg (z i) (z j))
    (by simp [hrot, hql, hdel, hij])
  have hL' : (0 : ℝ) < 2 * L := by exact_mod_cast (by omega : 0 < 2 * L)
  rw [div_le_iff₀ hL']
  linarith

/-- Fekete points of all degrees are separated with the constant `1`. -/
theorem IsFekete.isSepAt (hd : 1 ≤ d) {z : Fin n → Sph d} (h : IsFekete L z) :
    IsSepAt 1 L z := by
  intro i j hij
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hn : n = 1 := by rw [h.card_eq, dimPoly_zero]
    subst hn
    exact absurd (Subsingleton.elim i j) hij
  · refine le_trans ?_ (h.pi_div_le_geoDist hd hL hij)
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three]

/-- An array of Fekete points is uniformly separated. -/
theorem IsFeketeArray.uniformlySeparated (hd : 1 ≤ d) {Z : TriangularArray d}
    (h : IsFeketeArray Z) : UniformlySeparated Z :=
  ⟨1, one_pos, fun L ↦ (h L).isSepAt hd⟩

end FeketeSphere
