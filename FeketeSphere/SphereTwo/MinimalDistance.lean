/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.SphereTwo.Cell
public import FeketeSphere.Equidistribution

/-!
# The minimal distance of Fekete points in `𝕊²` (M14)

The bound of L. Fejes Tóth for the minimal distance of `n` points of `𝕊²`, the constant
`κ = 4 (π/√12)^{1/2} = 3.80925…`, and the two estimates of p. 520–521 of the paper for Fekete
points: `min d(z_i, z_j) ≤ κ/L`, and `≤ (κ + ε)/L` in every cap of radius `α/L`, `α = α(ε)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace FeketeSphere

/-- The angle `ω_n = n/(n - 2) · π/6`. -/
def fejesTothAngle (n : ℕ) : ℝ := (n : ℝ) / (n - 2) * (Real.pi / 6)

/-- Fejes Tóth's bound `arccos ((cot² ω_n - 1)/2)` for the minimal distance of `n` points of
`𝕊²`. -/
def fejesTothBound (n : ℕ) : ℝ := Real.arccos ((Real.cot (fejesTothAngle n) ^ 2 - 1) / 2)

/-- The constant `κ = 4 (π/√12)^{1/2}`. -/
def kappa : ℝ := 4 * √(Real.pi / √12)

/-! ### The constant `κ` -/

private lemma kappa_nonneg : 0 ≤ kappa := by unfold kappa; positivity

private lemma sqrt_twelve : √12 = 2 * √3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma kappa_sq : kappa ^ 2 = 16 * (Real.pi / √12) := by
  rw [kappa, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

private lemma sqrt_three_mul_kappa_sq : √3 / 4 * kappa ^ 2 = 2 * Real.pi := by
  have h3 : √3 ≠ 0 := by positivity
  rw [kappa_sq, sqrt_twelve]
  field_simp
  ring

/-- `κ = 3.80925…`. -/
theorem kappa_bounds : 3.80925 < kappa ∧ kappa < 3.80926 := by
  have h1 : (3.4641016 : ℝ) < √12 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √12 < 3.4641017 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < √12 := by positivity
  have hlo : (3.80925 : ℝ) ^ 2 < kappa ^ 2 := by
    rw [kappa_sq, mul_div_assoc', lt_div_iff₀ hs]
    linarith [Real.pi_gt_d6]
  have hhi : kappa ^ 2 < (3.80926 : ℝ) ^ 2 := by
    rw [kappa_sq, mul_div_assoc', div_lt_iff₀ hs]
    linarith [Real.pi_lt_d6]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 kappa_nonneg hlo, lt_of_pow_lt_pow_left₀ 2 (by norm_num) hhi⟩

/-! ### The angle `ω_n` and the bound `δ_n` -/

private lemma six_mul_angle_sub_pi {n : ℕ} (hn : 3 ≤ n) :
    6 * fejesTothAngle n - Real.pi = 2 * Real.pi / (n - 2) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold fejesTothAngle
  field_simp
  ring

private lemma angle_mem {n : ℕ} (hn : 3 ≤ n) :
    fejesTothAngle n ∈ Ioc (Real.pi / 6) (Real.pi / 2) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := six_mul_angle_sub_pi hn
  have h2 : 0 < 2 * Real.pi / ((n : ℝ) - 2) := div_pos Real.two_pi_pos (by linarith)
  have h3 : 2 * Real.pi / ((n : ℝ) - 2) ≤ 2 * Real.pi :=
    div_le_self Real.two_pi_pos.le (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma half_lt_sin_angle {n : ℕ} (hn : 3 ≤ n) : 1 / 2 < Real.sin (fejesTothAngle n) := by
  have h := angle_mem hn
  have hp := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h.2 h.1

private lemma cot_formula {n : ℕ} (hn : 3 ≤ n) :
    (Real.cot (fejesTothAngle n) ^ 2 - 1) / 2 =
      1 / (2 * Real.sin (fejesTothAngle n) ^ 2) - 1 := by
  have hs : Real.sin (fejesTothAngle n) ≠ 0 := by linarith [half_lt_sin_angle hn]
  rw [Real.cot_eq_cos_div_sin, div_pow, Real.cos_sq']
  field_simp
  ring

private lemma cot_value_mem {n : ℕ} (hn : 3 ≤ n) :
    1 / (2 * Real.sin (fejesTothAngle n) ^ 2) - 1 ∈ Ico (-(1 / 2) : ℝ) 1 := by
  have h := half_lt_sin_angle hn
  have h1 := Real.sin_le_one (fejesTothAngle n)
  have h2 : 1 / 4 < Real.sin (fejesTothAngle n) ^ 2 := by nlinarith
  have h3 : Real.sin (fejesTothAngle n) ^ 2 ≤ 1 := by nlinarith
  constructor
  · have : 1 / 2 ≤ 1 / (2 * Real.sin (fejesTothAngle n) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have : 1 / (2 * Real.sin (fejesTothAngle n) ^ 2) < 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

private lemma cos_bound {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (fejesTothBound n) = 1 / (2 * Real.sin (fejesTothAngle n) ^ 2) - 1 := by
  have h := cot_value_mem hn
  rw [fejesTothBound, cot_formula hn, Real.cos_arccos (by linarith [h.1]) h.2.le]

private lemma bound_pos {n : ℕ} (hn : 3 ≤ n) : 0 < fejesTothBound n := by
  rw [fejesTothBound, cot_formula hn, Real.arccos_pos]
  exact (cot_value_mem hn).2

private lemma cos_half_bound {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (fejesTothBound n / 2) = 1 / (2 * Real.sin (fejesTothAngle n)) := by
  have hs : 0 < Real.sin (fejesTothAngle n) := by linarith [half_lt_sin_angle hn]
  have h0 : 0 ≤ fejesTothBound n := Real.arccos_nonneg _
  have h1 : fejesTothBound n ≤ Real.pi := Real.arccos_le_pi _
  rw [Real.cos_half (by linarith [Real.pi_pos]) h1, cos_bound hn,
    show (1 + (1 / (2 * Real.sin (fejesTothAngle n) ^ 2) - 1)) / 2 =
      (1 / (2 * Real.sin (fejesTothAngle n))) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]

private lemma arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
  have hp := Real.pi_pos
  rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub, Real.arccos_cos] <;> linarith

private lemma bound_lt {n : ℕ} (hn : 4 ≤ n) : fejesTothBound n < 2 * Real.pi / 3 := by
  have hn3 : 3 ≤ n := by lia
  have hp := Real.pi_pos
  have hω := angle_mem hn3
  have hlt : fejesTothAngle n < Real.pi / 2 := by
    have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := six_mul_angle_sub_pi hn3
    have h2 : 2 * Real.pi / ((n : ℝ) - 2) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hs1 : Real.sin (fejesTothAngle n) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hω.1]) le_rfl hlt
  have hs := half_lt_sin_angle hn3
  have h := cot_value_mem hn3
  rw [← arccos_neg_half, fejesTothBound, cot_formula hn3]
  refine Real.arccos_lt_arccos (by norm_num) ?_ h.2.le
  have : 1 / 2 < 1 / (2 * Real.sin (fejesTothAngle n) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

private lemma exists_isEquilateral_bound {n : ℕ} (hn : 4 ≤ n) :
    ∃ R, IsEquilateral (fejesTothBound n) (2 * fejesTothAngle n) R := by
  have hn3 : 3 ≤ n := by lia
  have hp := Real.pi_pos
  obtain ⟨A, R, h⟩ := exists_isEquilateral ⟨bound_pos hn3, bound_lt hn⟩
  have hω := angle_mem hn3
  have hs : 0 < Real.sin (fejesTothAngle n) := by linarith [half_lt_sin_angle hn3]
  have h1 := h.cos_mul_sin
  rw [cos_half_bound hn3] at h1
  field_simp at h1
  have h2 : Real.sin (A / 2) = Real.sin (fejesTothAngle n) := by linarith
  have h3 : A / 2 = fejesTothAngle n :=
    Real.injOn_sin ⟨by linarith [h.angle_mem.1], by linarith [h.angle_mem.2]⟩
      ⟨by linarith [hω.1], hω.2⟩ h2
  have h4 : A = 2 * fejesTothAngle n := by linarith
  exact ⟨R, h4 ▸ h⟩

private lemma sq_bound_le {n : ℕ} (hn : 4 ≤ n) :
    √3 / 4 * fejesTothBound n ^ 2 ≤ 2 * Real.pi / (n - 2) := by
  obtain ⟨R, h⟩ := exists_isEquilateral_bound hn
  have h1 := h.sq_le
  rw [← six_mul_angle_sub_pi (by lia : 3 ≤ n)]
  linarith

private lemma fejesToth_three (x : Fin 3 → Sph 2) :
    ∃ i j, i ≠ j ∧ geoDist (x i) (x j) ≤ fejesTothBound 3 := by
  have hb : fejesTothBound 3 = Real.arccos (-(1 / 2)) := by
    have h : fejesTothAngle 3 = Real.pi / 2 := by
      unfold fejesTothAngle; push_cast; ring
    rw [fejesTothBound, cot_formula le_rfl, h, Real.sin_pi_div_two]
    norm_num
  have key : ∃ i j : Fin 3, i ≠ j ∧ -(1 / 2) ≤
      inner ℝ (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3)) := by
    by_contra! hc
    have hn : ∀ i, ‖(x i : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun i ↦
      mem_sphere_zero_iff_norm.1 (x i).property
    have h := sq_nonneg ‖(x 0 : EuclideanSpace ℝ (Fin 3)) + x 1 + x 2‖
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hn, hn, hn] at h
    linarith [hc 0 1 (by decide), hc 0 2 (by decide), hc 1 2 (by decide)]
  obtain ⟨i, j, hij, h⟩ := key
  exact ⟨i, j, hij, hb ▸ Real.arccos_le_arccos h⟩

private lemma fejesToth_four {n : ℕ} (hn : 4 ≤ n) (x : Fin n → Sph 2) :
    ∃ i j, i ≠ j ∧ geoDist (x i) (x j) ≤ fejesTothBound n := by
  classical
  have hn3 : 3 ≤ n := by lia
  have := Real.pi_pos
  by_contra! hc
  have hne : (Finset.univ : Finset (Fin n)).offDiag.Nonempty :=
    ⟨(⟨0, by lia⟩, ⟨1, by lia⟩), by simp⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun q ↦ geoDist (x q.1) (x q.2)) hne
  have hm : fejesTothBound n < geoDist (x q.1) (x q.2) :=
    hc _ _ (Finset.mem_offDiag.1 hq).2.2
  have hδ0 := bound_pos hn3
  obtain ⟨δ, hδ1, hδ2⟩ := exists_between (lt_min hm (bound_lt hn))
  have hδm : δ < geoDist (x q.1) (x q.2) := hδ2.trans_le (min_le_left _ _)
  have hδ3 : δ < 2 * Real.pi / 3 := hδ2.trans_le (min_le_right _ _)
  obtain ⟨A, R, h⟩ := exists_isEquilateral ⟨hδ0.trans hδ1, hδ3⟩
  have hsep : ∀ i j, i ≠ j → δ ≤ geoDist (x i) (x j) := fun i j hij ↦
    hδm.le.trans (hmin (i, j) (by simpa using hij))
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra h'
    have h1 := hsep i j h'
    rw [hij, geoDist_self] at h1
    linarith
  have hcard := h.card_mul_le (Finset.univ.image x) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro v ⟨i, rfl⟩ v' ⟨j, rfl⟩ hvv
    exact hsep i j fun e ↦ hvv (by rw [e])) (S := univ) (fun _ _ ↦ subset_univ _)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    surface_two_real_univ] at hcard
  -- the angle for `δ` is larger than `2ω_n`
  have hω := angle_mem hn3
  have hA := h.angle_mem
  have hA2 : fejesTothAngle n < A / 2 := by
    refine (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [hω.1], hω.2⟩
      ⟨by linarith [hA.1], by linarith [hA.2]⟩).1 ?_
    have hs : 0 < Real.sin (fejesTothAngle n) := by linarith [half_lt_sin_angle hn3]
    have hcos : Real.cos (δ / 2) < Real.cos (fejesTothBound n / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hsA : 0 < Real.sin (A / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hA.1]) (by linarith [hA.2])
    have h1 := mul_lt_mul_of_pos_right hcos hsA
    rw [h.cos_mul_sin, cos_half_bound hn3, div_mul_eq_mul_div, one_mul,
      lt_div_iff₀ (by positivity)] at h1
    linarith
  have hA0 : 0 < A := by linarith [hA.1]
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : (n : ℝ) - 2 ≤ n * Real.pi / (3 * A) := by
    have h6 : (n : ℝ) * (1 - Real.pi / (3 * A)) ≤ 2 := by
      refine le_of_mul_le_mul_right ?_ Real.two_pi_pos
      linarith
    rw [mul_div_assoc]
    linarith
  rw [le_div_iff₀ (by positivity)] at h5
  have h7 := six_mul_angle_sub_pi hn3
  rw [eq_div_iff (by linarith)] at h7
  have h8 := mul_lt_mul_of_pos_right hA2 (by linarith : (0 : ℝ) < n - 2)
  nlinarith

/-- **L. Fejes Tóth**: among `n ≥ 3` points of `𝕊²` there are two at distance at most
`arccos ((cot² ω_n - 1)/2)`. -/
theorem fejesToth {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Sph 2) :
    ∃ i j, i ≠ j ∧ geoDist (x i) (x j) ≤ fejesTothBound n := by
  rcases hn.eq_or_lt with rfl | h
  · exact fejesToth_three x
  · exact fejesToth_four h x

theorem dimPoly_two (L : ℕ) : dimPoly 2 L = (L + 1) ^ 2 := by
  have h := dimPoly_eq (d := 2) (by norm_num) L
  rw [show 2 + L - 1 = L + 1 by lia, Nat.choose_succ_self_right] at h
  have h' : (dimPoly 2 L : ℝ) = ((L + 1) ^ 2 : ℕ) := by
    rw [h]; push_cast; ring
  exact_mod_cast h'

private lemma four_le_sq {L : ℕ} (hL : 1 ≤ L) : 4 ≤ (L + 1) ^ 2 :=
  Nat.pow_le_pow_left (by lia : 2 ≤ L + 1) 2

/-- `L arccos ((cot² ω_L - 1)/2) ≤ κ`. -/
theorem mul_fejesTothBound_le {L : ℕ} (hL : 1 ≤ L) :
    L * fejesTothBound ((L + 1) ^ 2) ≤ kappa := by
  have h := sq_bound_le (four_le_sq hL)
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (L : ℝ) ^ 2 ≤ (((L + 1) ^ 2 : ℕ) : ℝ) - 2 := by
    push_cast; nlinarith
  have h3 : √3 / 4 * (L * fejesTothBound ((L + 1) ^ 2)) ^ 2 ≤ √3 / 4 * kappa ^ 2 := by
    rw [sqrt_three_mul_kappa_sq]
    have h4 : (0 : ℝ) < L ^ 2 := by positivity
    rw [le_div_iff₀ (h4.trans_le h2)] at h
    have h5 : 0 ≤ √3 / 4 * fejesTothBound ((L + 1) ^ 2) ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h2 h5
    linear_combination h6 + h
  exact le_of_pow_le_pow_left₀ two_ne_zero kappa_nonneg
    (le_of_mul_le_mul_left h3 (by positivity))

/-! ### Monotonicity of `L δ_L` -/

/-- `tan` is superlinear: `c tan t ≤ tan (c t)` for `c ≥ 1`. -/
private lemma mul_tan_le_tan_mul {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hct : c * t < Real.pi / 2) :
    c * Real.tan t ≤ Real.tan (c * t) := by
  have hp := Real.pi_pos
  have hc0 : 0 ≤ c := by linarith
  have hmem : ∀ u ∈ Icc 0 t, 0 < Real.cos (c * u) ∧ 0 < Real.cos u ∧
      Real.cos (c * u) ≤ Real.cos u := by
    intro u hu
    have h1 : u ≤ c * u := le_mul_of_one_le_left hu.1 hc
    have h2 : c * u ≤ c * t := mul_le_mul_of_nonneg_left hu.2 hc0
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith⟩,
      Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith) h1⟩
  have hd : ∀ u ∈ Icc 0 t, HasDerivAt (fun u ↦ Real.tan (c * u) - c * Real.tan u)
      (1 / Real.cos (c * u) ^ 2 * c - c * (1 / Real.cos u ^ 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ ↦ c * u) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    exact ((Real.hasDerivAt_tan (hmem u hu).1.ne').comp u h1).sub
      ((Real.hasDerivAt_tan (hmem u hu).2.1.ne').const_mul c)
  have hmono : MonotoneOn (fun u ↦ Real.tan (c * u) - c * Real.tan u) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ ?_
    obtain ⟨h1, -, h3⟩ := hmem u (interior_subset hu)
    have h4 : 1 / Real.cos u ^ 2 ≤ 1 / Real.cos (c * u) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le h3 2)
    have h5 := mul_le_mul_of_nonneg_left h4 hc0
    linarith
  have h := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [mul_zero, Real.tan_zero, sub_zero] at h
  linarith

/-- The spherical excess `3A - π` as a function of the half side. -/
private def excess (x : ℝ) : ℝ := 6 * Real.arcsin (1 / (2 * Real.cos x)) - Real.pi

private lemma excess_zero : excess 0 = 0 := by
  have h : Real.arcsin (1 / 2) = Real.pi / 6 := by
    have hp := Real.pi_pos
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
  rw [excess, Real.cos_zero, mul_one, h]
  ring

private lemma half_lt_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 3) : 1 / 2 < Real.cos x := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1

private lemma hasDerivAt_excess {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 3) :
    HasDerivAt excess (6 * Real.tan x / √(4 * Real.cos x ^ 2 - 1)) x := by
  have hc := half_lt_cos h0 h1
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

/-- `excess x / x²` increases. -/
private lemma sq_mul_excess_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 3) :
    (b / a) ^ 2 * excess a ≤ excess b := by
  have := Real.pi_pos
  set c := b / a
  have hc1 : 1 ≤ c := (one_le_div ha).2 hab
  have hc0 : 0 ≤ c := by linarith
  have hca : c * a = b := div_mul_cancel₀ b ha.ne'
  have hmem : ∀ t ∈ Icc 0 a, t ≤ c * t ∧ c * t < Real.pi / 3 := by
    intro t ht
    refine ⟨le_mul_of_one_le_left ht.1 hc1, lt_of_le_of_lt ?_ hb⟩
    rw [← hca]
    exact mul_le_mul_of_nonneg_left ht.2 hc0
  have hd : ∀ t ∈ Icc 0 a, HasDerivAt (fun t ↦ excess (c * t) - c ^ 2 * excess t)
      (6 * Real.tan (c * t) / √(4 * Real.cos (c * t) ^ 2 - 1) * c -
        c ^ 2 * (6 * Real.tan t / √(4 * Real.cos t ^ 2 - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    obtain ⟨h2, h3⟩ := hmem t ht
    exact ((hasDerivAt_excess (mul_nonneg hc0 ht.1) h3).comp t h1).sub
      ((hasDerivAt_excess ht.1 (h2.trans_lt h3)).const_mul _)
  have hmono : MonotoneOn (fun t ↦ excess (c * t) - c ^ 2 * excess t) (Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    obtain ⟨h2, h3⟩ := hmem t ht'
    have htan := mul_tan_le_tan_mul hc1 ht'.1 (by linarith : c * t < Real.pi / 2)
    have htan0 : 0 ≤ Real.tan t :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht'.1 (by linarith)
    have hcos := half_lt_cos (mul_nonneg hc0 ht'.1) h3
    have hcos' : Real.cos (c * t) ≤ Real.cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi ht'.1 (by linarith) h2
    have hD : 0 < √(4 * Real.cos (c * t) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have hDle : √(4 * Real.cos (c * t) ^ 2 - 1) ≤ √(4 * Real.cos t ^ 2 - 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have key : c * Real.tan t / √(4 * Real.cos t ^ 2 - 1) ≤
        Real.tan (c * t) / √(4 * Real.cos (c * t) ^ 2 - 1) :=
      div_le_div₀ ((mul_nonneg hc0 htan0).trans htan) htan hD hDle
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 6))
    rw [sub_nonneg]
    convert this using 1 <;> ring
  have h := hmono (left_mem_Icc.2 ha.le) (right_mem_Icc.2 ha.le) ha.le
  simp only [mul_zero, excess_zero, hca, sub_zero] at h
  linarith

private lemma excess_half_bound {n : ℕ} (hn : 3 ≤ n) :
    excess (fejesTothBound n / 2) = 2 * Real.pi / (n - 2) := by
  have hω := angle_mem hn
  have hs : Real.sin (fejesTothAngle n) ≠ 0 := by linarith [half_lt_sin_angle hn]
  have h : 1 / (2 * Real.cos (fejesTothBound n / 2)) = Real.sin (fejesTothAngle n) := by
    rw [cos_half_bound hn]; field_simp
  rw [excess, h, Real.arcsin_sin (by linarith [hω.1, Real.pi_pos]) hω.2,
    six_mul_angle_sub_pi hn]

private lemma bound_anti {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    fejesTothBound n ≤ fejesTothBound m := by
  have hn : 3 ≤ n := hm.trans hmn
  have hp := Real.pi_pos
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hω : fejesTothAngle n ≤ fejesTothAngle m := by
    have h3 := six_mul_angle_sub_pi hm
    have h4 := six_mul_angle_sub_pi hn
    have h5 : 2 * Real.pi / ((n : ℝ) - 2) ≤ 2 * Real.pi / ((m : ℝ) - 2) :=
      div_le_div_of_nonneg_left Real.two_pi_pos.le (by linarith) (by linarith)
    linarith
  have hs : Real.sin (fejesTothAngle n) ≤ Real.sin (fejesTothAngle m) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(angle_mem hn).1]) (angle_mem hm).2 hω
  have hs0 : 0 < Real.sin (fejesTothAngle n) := by linarith [half_lt_sin_angle hn]
  have : 0 < Real.sin (fejesTothAngle m) := hs0.trans_le hs
  rw [fejesTothBound, fejesTothBound, cot_formula hm, cot_formula hn]
  refine Real.arccos_le_arccos (sub_le_sub_right ?_ 1)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs 2) (by norm_num))

/-- The sequence `L arccos ((cot² ω_L - 1)/2)` is increasing (the arrow `↗` of p. 520). -/
theorem mul_fejesTothBound_le_succ {L : ℕ} (hL : 1 ≤ L) :
    L * fejesTothBound ((L + 1) ^ 2) ≤ ((L + 1 : ℕ) : ℝ) * fejesTothBound ((L + 2) ^ 2) := by
  have hn : 3 ≤ (L + 1) ^ 2 := le_trans (by norm_num) (four_le_sq hL)
  have hn' : 3 ≤ (L + 2) ^ 2 := hn.trans (Nat.pow_le_pow_left (by lia) 2)
  set a := fejesTothBound ((L + 2) ^ 2) / 2 with ha
  set b := fejesTothBound ((L + 1) ^ 2) / 2 with hb
  have ha0 : 0 < a := half_pos (bound_pos hn')
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (bound_anti hn (Nat.pow_le_pow_left (by lia) 2)) two_pos.le
  have hb3 : b < Real.pi / 3 := by
    have := bound_lt (four_le_sq hL)
    rw [hb]; linarith
  have h := sq_mul_excess_le ha0 hab hb3
  rw [ha, hb, excess_half_bound hn, excess_half_bound hn', ← ha, ← hb] at h
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : (((L + 1) ^ 2 : ℕ) : ℝ) - 2 = (L : ℝ) ^ 2 + 2 * L - 1 := by push_cast; ring
  have hv : (((L + 2) ^ 2 : ℕ) : ℝ) - 2 = (L : ℝ) ^ 2 + 4 * L + 2 := by push_cast; ring
  rw [hu, hv] at h
  have hu0 : 0 < (L : ℝ) ^ 2 + 2 * L - 1 := by nlinarith
  have hv0 : 0 < (L : ℝ) ^ 2 + 4 * L + 2 := by positivity
  have h2 : b ^ 2 * ((L : ℝ) ^ 2 + 2 * L - 1) ≤ a ^ 2 * ((L : ℝ) ^ 2 + 4 * L + 2) := by
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hu0] at h
    refine le_of_mul_le_mul_left ?_ Real.two_pi_pos
    linear_combination h
  have h3 : (L * b) ^ 2 ≤ ((L + 1) * a) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hu0
    have h4 : (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 + 4 * L + 2) ≤
        ((L : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 + 2 * L - 1) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (L : ℝ))
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg a)
    linear_combination h5 + h6
  have h7 := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) ha0.le) h3
  have e1 : fejesTothBound ((L + 1) ^ 2) = 2 * b := by rw [hb]; ring
  have e2 : fejesTothBound ((L + 2) ^ 2) = 2 * a := by rw [ha]; ring
  rw [e1, e2]
  push_cast
  linear_combination 2 * h7

/-! ### The limit -/

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = Real.sinc (x / 2) ^ 2 * x ^ 2 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cos_sq'] at h1
    rw [h1]; ring
  rw [Real.sinc_of_ne_zero (div_ne_zero hx two_ne_zero), h]
  field_simp
  ring

private lemma tendsto_sq_mul_one_sub_cos (x : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (1 - Real.cos (x / L))) atTop (𝓝 (x ^ 2 / 2)) := by
  have h1 : Tendsto (fun L : ℕ ↦ x / L / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat x).div_const 2
  have h2 := (((Real.continuous_sinc.tendsto 0).comp h1).pow 2).mul_const (x ^ 2 / 2)
  rw [Real.sinc_zero, one_pow, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  rw [Function.comp_apply, one_sub_cos_eq (x / L)]
  field_simp

private lemma tendsto_sq_mul_angle :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (fejesTothAngle ((L + 1) ^ 2) - Real.pi / 6)) atTop
      (𝓝 (Real.pi / 3)) := by
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have h1 : Tendsto (fun L : ℕ ↦ Real.pi / 3 / (1 + 2 * (1 / (L : ℝ)) - (1 / (L : ℝ)) ^ 2))
      atTop (𝓝 (Real.pi / 3 / (1 + 2 * 0 - 0 ^ 2))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add (h0.const_mul 2)).sub (h0.pow 2))
      (by norm_num)
  rw [show Real.pi / 3 / (1 + 2 * 0 - 0 ^ 2) = Real.pi / 3 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h2 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : (L : ℝ) ≠ 0 := by positivity
  have : (L : ℝ) ^ 2 + 2 * L - 1 ≠ 0 := by nlinarith
  have h5 := six_mul_angle_sub_pi (le_trans (by norm_num) (four_le_sq hL))
  rw [show (((L + 1) ^ 2 : ℕ) : ℝ) - 2 = (L : ℝ) ^ 2 + 2 * L - 1 by push_cast; ring] at h5
  rw [show fejesTothAngle ((L + 1) ^ 2) - Real.pi / 6 =
    Real.pi / 3 / ((L : ℝ) ^ 2 + 2 * L - 1) by linear_combination h5 / 6]
  field_simp

private lemma tendsto_sq_mul_one_sub_cos_bound :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (1 - Real.cos (fejesTothBound ((L + 1) ^ 2)))) atTop
      (𝓝 (kappa ^ 2 / 2)) := by
  have := Real.pi_pos
  set f : ℝ → ℝ := fun ω ↦ 2 - (2 * Real.sin ω ^ 2)⁻¹ with hf
  have hf0 : f (Real.pi / 6) = 0 := by
    simp only [hf, Real.sin_pi_div_six]; norm_num
  have hd : HasDerivAt f (4 * √3) (Real.pi / 6) := by
    have h := ((((Real.hasDerivAt_sin (Real.pi / 6)).pow 2).const_mul 2).inv
      (by rw [Pi.pow_apply, Real.sin_pi_div_six]; norm_num)).const_sub 2
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Real.sin_pi_div_six, Real.cos_pi_div_six]
    ring
  have hω : Tendsto (fun L : ℕ ↦ fejesTothAngle ((L + 1) ^ 2)) atTop
      (𝓝[≠] (Real.pi / 6)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := tendsto_sq_mul_angle.mul
        ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).pow 2)
      rw [zero_pow two_ne_zero, mul_zero] at h1
      have h2 := h1.add_const (Real.pi / 6)
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with L hL
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
      field_simp
      ring
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact (angle_mem (le_trans (by norm_num) (four_le_sq hL))).1.ne'
  have h := tendsto_sq_mul_angle.mul (hd.tendsto_slope.comp hω)
  have e : Real.pi / 3 * (4 * √3) = kappa ^ 2 / 2 := by
    have h3 : √3 ≠ 0 := by positivity
    rw [kappa_sq, sqrt_twelve]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hn : 3 ≤ (L + 1) ^ 2 := le_trans (by norm_num) (four_le_sq hL)
  have h1 : fejesTothAngle ((L + 1) ^ 2) - Real.pi / 6 ≠ 0 :=
    sub_ne_zero.2 (angle_mem hn).1.ne'
  have h2 : f (fejesTothAngle ((L + 1) ^ 2)) = 1 - Real.cos (fejesTothBound ((L + 1) ^ 2)) := by
    rw [cos_bound hn, hf, one_div]; ring
  rw [Function.comp_apply, slope_def_field, hf0, sub_zero, h2, mul_assoc, mul_div_cancel₀ _ h1]

/-- `L arccos ((cot² ω_L - 1)/2) → κ`. -/
theorem tendsto_mul_fejesTothBound :
    Tendsto (fun L : ℕ ↦ L * fejesTothBound ((L + 1) ^ 2)) atTop (𝓝 kappa) := by
  have hδ : Tendsto (fun L : ℕ ↦ fejesTothBound ((L + 1) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun L ↦ Real.arccos_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat kappa)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have h1 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [le_div_iff₀ h1, mul_comm]
    exact mul_fejesTothBound_le hL
  have hs : Tendsto (fun L : ℕ ↦ Real.sinc (fejesTothBound ((L + 1) ^ 2) / 2)) atTop (𝓝 1) := by
    have h := hδ.div_const 2
    rw [zero_div] at h
    have h' := (Real.continuous_sinc.tendsto 0).comp h
    rwa [Real.sinc_zero] at h'
  have h := (tendsto_sq_mul_one_sub_cos_bound.const_mul 2).div (hs.pow 2) (by norm_num)
  rw [show 2 * (kappa ^ 2 / 2) / 1 ^ 2 = kappa ^ 2 by ring] at h
  have h' : Tendsto (fun L : ℕ ↦ (L * fejesTothBound ((L + 1) ^ 2)) ^ 2) atTop
      (𝓝 (kappa ^ 2)) := by
    refine h.congr' ?_
    filter_upwards [hs.eventually_ne one_ne_zero] with L hL
    rw [Pi.div_apply, one_sub_cos_eq]
    field_simp
  have h'' := h'.sqrt
  rw [Real.sqrt_sq kappa_nonneg] at h''
  exact h''.congr fun L ↦ Real.sqrt_sq (mul_nonneg L.cast_nonneg (Real.arccos_nonneg _))

/-- Among Fekete points of degree `L ≥ 1` of `𝕊²` there are two at distance at most `κ/L`. -/
theorem IsFekete.exists_geoDist_le {L n : ℕ} (hL : 1 ≤ L) {z : Fin n → Sph 2}
    (hz : IsFekete L z) : ∃ i j, i ≠ j ∧ geoDist (z i) (z j) ≤ kappa / L := by
  have h := hz.card_eq
  rw [dimPoly_two] at h
  subst h
  obtain ⟨i, j, hij, h⟩ := fejesToth (le_trans (by norm_num) (four_le_sq hL)) z
  refine ⟨i, j, hij, h.trans ?_⟩
  have h1 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ h1, mul_comm]
  exact mul_fejesTothBound_le hL

/-! ### The local estimate -/

private lemma normSurface_two_real_cap (z : Sph 2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ Real.pi) :
    (normSurface 2).real (cap z r) = (1 - Real.cos r) / 2 := by
  have := Real.pi_pos
  rw [normSurface_real_eq, surface_two_real_cap z h0 h1, surface_two_real_univ]
  field_simp
  ring

/-- The estimate of p. 521 for large `L`. -/
private lemma exists_geoDist_le_of_large {Z : TriangularArray 2} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) : ∃ α : ℝ, 0 < α ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Sph 2, ∃ i j, i ≠ j ∧
      Z.pt L i ∈ cap z (α / L) ∧ Z.pt L j ∈ cap z (α / L) ∧
        geoDist (Z.pt L i) (Z.pt L j) ≤ (kappa + ε) / L := by
  classical
  have hp := Real.pi_pos
  set s := kappa + ε
  have hs0 : 0 < s := by linarith [kappa_nonneg]
  set c := √3 / 4 * s ^ 2 with hc
  have hc2 : 2 * Real.pi < c := by
    rw [← sqrt_three_mul_kappa_sq, hc]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith) kappa_nonneg two_ne_zero) (by positivity)
  have hc0 : 0 < c := by linarith [Real.two_pi_pos]
  set ε₁ := (c - 2 * Real.pi) / (2 * c) with hε₁
  have hε₁0 : 0 < ε₁ := div_pos (by linarith) (by positivity)
  set k := (1 - ε₁) * c with hk
  have hk' : k = (c + 2 * Real.pi) / 2 := by
    rw [hk, hε₁]; field_simp; ring
  have hk2 : 2 * Real.pi < k := by linarith
  have hk0 : 0 < k := by linarith [Real.two_pi_pos]
  have hε₁1 : 0 ≤ 1 - ε₁ := (pos_of_mul_pos_left hk0 hc0.le).le
  have hdens : ENNReal.ofReal 1 ≤ lowerDensity Z := by
    rw [(hZ.density_eq_one (by norm_num)).1, ENNReal.ofReal_one]
  obtain ⟨α₀, hα₀⟩ := (le_lowerDensity_iff Z).1 hdens ε₁ hε₁0
  have hev : ∀ᶠ α : ℝ in atTop, 2 * Real.pi * (1 + s / α) ^ 2 < k := by
    have h1 : Tendsto (fun α : ℝ ↦ 2 * Real.pi * (1 + s / α) ^ 2) atTop
        (𝓝 (2 * Real.pi * (1 + 0) ^ 2)) :=
      (((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).pow 2).const_mul _
    rw [add_zero, one_pow, mul_one] at h1
    exact h1.eventually_lt_const hk2
  obtain ⟨α, hαk, hαα₀, hα0⟩ :=
    (hev.and ((eventually_ge_atTop α₀).and (eventually_gt_atTop 0))).exists
  set β := α + s with hβ
  have : 0 < β := by linarith
  have hkβ : 2 * Real.pi * β ^ 2 < k * α ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hαk (pow_pos hα0 2)
    have h2 : (1 + s / α) * α = β := by rw [hβ]; field_simp
    rwa [mul_assoc, ← mul_pow, h2] at h1
  have han : ∀ᶠ L : ℕ in atTop, 2 * (Real.pi + c * (1 / (L : ℝ)) ^ 2) *
      ((L : ℝ) ^ 2 * (1 - Real.cos (β / L))) < k * ((L : ℝ) ^ 2 * (1 - Real.cos (α / L))) := by
    have h1 := ((((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).pow 2).const_mul
      c).const_add Real.pi).const_mul 2 |>.mul (tendsto_sq_mul_one_sub_cos β)
    have h2 := (tendsto_sq_mul_one_sub_cos α).const_mul k
    refine h1.eventually_lt h2 ?_
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    linarith
  refine ⟨α, hα0, ?_⟩
  filter_upwards [hα₀ α hαα₀, han, eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat s).eventually_lt_const
      (by positivity : (0 : ℝ) < 2 * Real.pi / 3),
    (tendsto_const_div_atTop_nhds_zero_nat β).eventually_le_const hp]
    with L hdL hanL hL hsL hβL z
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra hcon
  set δ := s / L with hδ
  have hδ0 : 0 < δ := div_pos hs0 hL0
  obtain ⟨A, R, h⟩ := exists_isEquilateral ⟨hδ0, hsL⟩
  set J := Finset.univ.filter fun j ↦ Z.pt L j ∈ cap z (α / L)
  have hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ < geoDist (Z.pt L i) (Z.pt L j) := by
    intro i hi j hj hij
    by_contra! hle
    exact hcon ⟨i, j, hij, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2, hle⟩
  have hinj : Set.InjOn (Z.pt L) J := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i hi j hj hne
    rw [hij, geoDist_self] at h1
    linarith
  have hcount : (J.image (Z.pt L)).card = Z.count L z (α / L) := by
    rw [Finset.card_image_of_injOn hinj, TriangularArray.count, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hcard := h.card_mul_le (J.image (Z.pt L)) (by
    simp only [Finset.mem_image]
    rintro v ⟨i, hi, rfl⟩ v' ⟨j, hj, rfl⟩ hvv
    exact (hsep i hi j hj fun e ↦ hvv (by rw [e])).le) (S := cap z (β / L)) (by
    simp only [Finset.mem_image]
    rintro v ⟨i, hi, rfl⟩ u hu
    have h1 : geoDist z (Z.pt L i) < α / L := (Finset.mem_filter.1 hi).2
    have h2 : geoDist (Z.pt L i) u < R := hu
    have h3 := geoDist_triangle z (Z.pt L i) u
    have h4 := h.radius_lt
    have h5 : β / L = α / L + δ := by rw [hβ, hδ, add_div]
    change geoDist z u < β / L
    linarith)
  have hαL : 0 ≤ α / L := by positivity
  have hαβ : α / L ≤ β / L := div_le_div_of_nonneg_right (by linarith) hL0.le
  rw [hcount, surface_two_real_cap z (by positivity) hβL] at hcard
  have hN := hdL z
  rw [normSurface_two_real_cap z hαL (hαβ.trans hβL), dimPoly_two] at hN
  set N : ℝ := (Z.count L z (α / L) : ℝ)
  set q := c * (1 / (L : ℝ)) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hcq : c = q * L ^ 2 := by rw [hq]; field_simp
  have hqE : q ≤ 3 * A - Real.pi := by
    refine le_trans (le_of_eq ?_) h.sq_le
    rw [hq, hc, hδ]; ring
  have hA0 : 0 < A := by linarith [h.angle_mem.1]
  have hfrac : q / (Real.pi + q) ≤ 1 - Real.pi / (3 * A) := by
    rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : N * q ≤ (1 - Real.cos (β / L)) * (Real.pi + q) := by
    have h2 : N * (1 - Real.pi / (3 * A)) ≤ 1 - Real.cos (β / L) := by
      refine le_of_mul_le_mul_right ?_ Real.two_pi_pos
      linear_combination hcard
    have h3 := (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)).trans h2
    rwa [mul_div_assoc', div_le_iff₀ (by positivity)] at h3
  have hcosα : 0 ≤ 1 - Real.cos (α / L) := by linarith [Real.cos_le_one (α / L)]
  have h4 : (1 - ε₁) * (L : ℝ) ^ 2 * ((1 - Real.cos (α / L)) / 2) ≤ N := by
    refine le_trans ?_ hN
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε₁1) (by positivity)
    push_cast
    exact pow_le_pow_left₀ hL0.le (by linarith) 2
  have h5 := (mul_le_mul_of_nonneg_right h4 hq0.le).trans h1
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2)
  have h7 : k * ((L : ℝ) ^ 2 * (1 - Real.cos (α / L))) ≤
      2 * (Real.pi + q) * ((L : ℝ) ^ 2 * (1 - Real.cos (β / L))) := by
    rw [hk, hcq]
    linear_combination h6
  exact absurd hanL (not_lt.2 h7)

/-- The uniform estimate of p. 521: for every `ε > 0` there is an `α` such that every cap of radius
`α/L` contains two Fekete points of degree `L` at distance at most `(κ + ε)/L`. -/
theorem IsFeketeArray.exists_geoDist_le {Z : TriangularArray 2} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) : ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : Sph 2, ∃ i j, i ≠ j ∧
      Z.pt L i ∈ cap z (α / L) ∧ Z.pt L j ∈ cap z (α / L) ∧
        geoDist (Z.pt L i) (Z.pt L j) ≤ (kappa + ε) / L := by
  obtain ⟨α, hα, hev⟩ := exists_geoDist_le_of_large hZ hε
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨max α (4 * (L₁ : ℝ)), lt_max_of_lt_left hα, fun L hL z ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rcases le_or_gt L₁ L with h | h
  · have hsub : cap z (α / L) ⊆ cap z (max α (4 * (L₁ : ℝ)) / L) := fun u hu ↦
      lt_of_lt_of_le hu (div_le_div_of_nonneg_right (le_max_left _ _) hL0.le)
    obtain ⟨i, j, hij, hi, hj, hd⟩ := hL₁ L h z
    exact ⟨i, j, hij, hsub hi, hsub hj, hd⟩
  · have huniv : cap z (max α (4 * (L₁ : ℝ)) / L) = univ := by
      refine cap_eq_univ z (Real.pi_lt_four.trans_le ?_)
      rw [le_div_iff₀ hL0]
      refine le_trans ?_ (le_max_right _ _)
      have : (L : ℝ) ≤ L₁ := by exact_mod_cast h.le
      linarith
    obtain ⟨i, j, hij, hd⟩ := (hZ L).exists_geoDist_le hL
    refine ⟨i, j, hij, huniv ▸ mem_univ _, huniv ▸ mem_univ _,
      hd.trans (div_le_div_of_nonneg_right (by linarith) hL0.le)⟩

end FeketeSphere
