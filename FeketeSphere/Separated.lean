/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Sphere.LocalBound
public import FeketeSphere.Dimension
public import FeketeSphere.CapMeasure

/-!
# Separated points and the Plancherel–Pólya inequality (M03)

Sums over separated points, the pointwise bound of `|Q|^p` by an average with a weight that decays,
and the Plancherel–Pólya inequality for separated points, quoted in the paper from J. Marzo,
J. Funct. Anal. 250 (2007), Corollary 4.6.

## Implementation notes

* SIMPLIFICATION: in `exists_sum_kernel_le` the factors `L^d` are not computed. The doubling
  property gives `σ(B(u, 1/L)) ≤ C σ(B(z_j, ρ))`, and this common factor is cancelled.
* SIMPLIFICATION: `exists_norm_rpow_le` is the case `m = 0` of `exists_norm_rpow_le_integral`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace FeketeSphere

variable {d : ℕ}

/-- The points `z_j` are separated with constant `δ` at the degree `L`: `d(z_j, z_k) ≥ δ/(L+1)`. -/
def IsSepAt (δ : ℝ) (L : ℕ) {n : ℕ} (z : Fin n → Sph d) : Prop :=
  ∀ j k, j ≠ k → δ / (L + 1) ≤ geoDist (z j) (z k)

/-- Change of the degree in the separation. -/
theorem IsSepAt.mono_degree {n L N : ℕ} {δ δ' : ℝ} {z : Fin n → Sph d}
    (h : δ' * (N + 1) ≤ δ * (L + 1)) (hz : IsSepAt δ N z) : IsSepAt δ' L z := by
  intro j k hjk
  refine le_trans ?_ (hz j k hjk)
  rwa [div_le_div_iff₀ (by positivity) (by positivity)]

/-- The bound of the sum of the kernel for `L ≥ 1`: the balls of radius `min δ 1 / (8L)` around the
points are disjoint, and each of them has a measure comparable to that of `B(u, 1/L)`. -/
private theorem exists_sum_kernel_le_of_pos (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ A : ℝ, 0 < A ∧ ∀ (L n : ℕ) (z : Fin n → Sph d), 1 ≤ L → IsSepAt δ L z → ∀ u : Sph d,
      ∑ j, ((1 + L * dist u (z j)) ^ m₀)⁻¹ ≤ A := by
  obtain ⟨D, hD⟩ := exists_mDoubling_surface hd
  obtain ⟨m₀, A, hker⟩ := exists_lintegral_kernel_le (d := d) D
  obtain ⟨K, hK⟩ := exists_surface_ball_comparable hd
  refine ⟨m₀, fun δ hδ ↦ ?_⟩
  set δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 / δ') one_lt_two
  set B : ℝ≥0 := K * D ^ k * 2 ^ m₀ * A with hB
  refine ⟨B + 1, by positivity, fun L n z hL hz u ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  set ρ : ℝ := δ' / (8 * L) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : ρ ≤ 2 := by
    rw [hρ, div_le_iff₀ (by positivity)]
    linarith
  have hLρ : L * ρ = δ' / 8 := by
    rw [hρ]
    field_simp
  set a : Fin n → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((1 + L * dist u (z j)) ^ m₀)⁻¹) with ha
  set f : Sph d → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (((1 + dist v u / (1 / L)) ^ m₀)⁻¹) with hf
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j ↦ ball (z j) ρ) := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    have h1 := (hz i j hij).trans (geoDist_le_two_mul_dist _ _)
    have h2 : δ' / (2 * L) ≤ δ / (L + 1) :=
      div_le_div₀ hδ.le (min_le_left _ _) (by positivity) (by linarith)
    have h3 : ρ + ρ = δ' / (2 * L) / 2 := by
      rw [hρ]
      field_simp
      ring
    linarith
  have hterm : ∀ j, a j * surface d (ball (z j) ρ) ≤
      2 ^ m₀ * ∫⁻ v in ball (z j) ρ, f v ∂(surface d) := by
    intro j
    rw [← setLIntegral_const, ← lintegral_const_mul' (2 ^ m₀ : ℝ≥0∞) f (by simp)]
    refine setLIntegral_mono' measurableSet_ball fun v hv ↦ ?_
    have h2m : (2 : ℝ≥0∞) ^ m₀ = ENNReal.ofReal (2 ^ m₀) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp only [ha, hf]
    rw [h2m, ← ENNReal.ofReal_mul (by positivity), dist_div_one_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvu : 1 + L * dist v u ≤ 2 * (1 + L * dist u (z j)) := by
      have h1 := mul_le_mul_of_nonneg_left (dist_triangle v (z j) u) hL0.le
      have h2 := mul_le_mul_of_nonneg_left (mem_ball.1 hv).le hL0.le
      rw [hLρ] at h2
      rw [dist_comm (z j) u] at h1
      have h3 : 0 ≤ L * dist u (z j) := by positivity
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hvu _
  have hsmall : ∀ j, surface d (ball u (1 / L)) ≤
      (K * D ^ k : ℝ≥0) * surface d (ball (z j) ρ) := by
    intro j
    have h1 : surface d (ball (z j) (1 / L)) ≤ D ^ k * surface d (ball (z j) ρ) := by
      refine hD.measure_ball_le (z j) k ?_
      have h2 : 1 ≤ 2 ^ k * (δ' / 8) := by
        rw [div_lt_iff₀ hδ'0] at hk
        linarith
      have h3 : 2 ^ k * ρ = 2 ^ k * (δ' / 8) / L := by
        rw [hρ]
        field_simp
      rw [h3]
      gcongr
    calc surface d (ball u (1 / L))
        ≤ K * surface d (ball (z j) (1 / L)) := (hK u (z j) _ hs hs2).2
      _ ≤ K * (D ^ k * surface d (ball (z j) ρ)) := by gcongr
      _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
  have hsum : (∑ j, a j) * surface d (ball u (1 / L)) ≤ B * surface d (ball u (1 / L)) := by
    calc (∑ j, a j) * surface d (ball u (1 / L))
        ≤ ∑ j, (K * D ^ k : ℝ≥0) * (2 ^ m₀ * ∫⁻ v in ball (z j) ρ, f v ∂(surface d)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc a j * surface d (ball u (1 / L))
              ≤ a j * ((K * D ^ k : ℝ≥0) * surface d (ball (z j) ρ)) := by
                gcongr
                exact hsmall j
            _ = (K * D ^ k : ℝ≥0) * (a j * surface d (ball (z j) ρ)) := by ring
            _ ≤ _ := by
                exact mul_le_mul_right (hterm j) _
      _ = (K * D ^ k : ℝ≥0) * (2 ^ m₀ * ∫⁻ v in ⋃ j ∈ Finset.univ, ball (z j) ρ, f v
            ∂(surface d)) := by
          rw [lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball, Finset.mul_sum,
            Finset.mul_sum]
      _ ≤ (K * D ^ k : ℝ≥0) * (2 ^ m₀ * (A * surface d (ball u (1 / L)))) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans
            (hker (surface d) hD m₀ le_rfl u (1 / L) hs)
      _ = B * surface d (ball u (1 / L)) := by
          rw [hB]
          push_cast
          ring
  have hne : surface d (ball u (1 / L)) ≠ 0 := (hK u u _ hs hs2).1
  have hfin : ∑ j, a j ≤ B := (ENNReal.mul_le_mul_iff_left hne (measure_ne_top _ _)).1 hsum
  have hnn : ∀ j, 0 ≤ ((1 + L * dist u (z j)) ^ m₀)⁻¹ := fun j ↦ by positivity
  rw [ha, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff B.coe_nonneg] at hfin
  linarith

/-- Sums over separated points of a kernel that decays: the exponent depends only on `d`, the
constant only on `d` and `δ`. -/
theorem exists_sum_kernel_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ u : Sph d,
      ∑ j, ((1 + L * dist u (z j)) ^ m₀)⁻¹ ≤ A := by
  obtain ⟨m₀, h⟩ := exists_sum_kernel_le_of_pos hd
  refine ⟨m₀, fun δ hδ ↦ ?_⟩
  obtain ⟨A, hA, hA'⟩ := h δ hδ
  have h3A : A ≤ 3 ^ m₀ * A := le_mul_of_one_le_left hA.le (one_le_pow₀ (by norm_num))
  refine ⟨3 ^ m₀ * A, by positivity, fun L n z hz u ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h1 : IsSepAt δ 1 z := hz.mono_degree (by push_cast; linarith)
    have h2 : ∀ j, ((3 : ℝ) ^ m₀)⁻¹ ≤ ((1 + ((1 : ℕ) : ℝ) * dist u (z j)) ^ m₀)⁻¹ := by
      intro j
      have h3 : dist u (z j) ≤ 2 := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
          norm_num)
      rw [Nat.cast_one, one_mul]
      gcongr
      linarith
    have h4 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2 j).trans
      (hA' 1 n z le_rfl h1 u)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), mul_comm A] at h4
    simpa using h4
  · exact (hA' L n z hL hz u).trans h3A

/-- The part of the sum far from `u` is small. -/
theorem exists_sum_kernel_far_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ (u : Sph d) (s : ℝ), 0 < s →
      ∀ J : Finset (Fin n), (∀ j ∈ J, s ≤ L * geoDist u (z j)) →
        ∑ j ∈ J, ((1 + L * dist u (z j)) ^ m₀)⁻¹ ≤ A / s := by
  obtain ⟨m₀, h⟩ := exists_sum_kernel_le hd
  refine ⟨m₀ + 1, fun δ hδ ↦ ?_⟩
  obtain ⟨A, hA, hA'⟩ := h δ hδ
  refine ⟨2 * A, by positivity, fun L n z hz u s hs J hJ ↦ ?_⟩
  have hterm : ∀ j ∈ J, ((1 + L * dist u (z j)) ^ (m₀ + 1))⁻¹ ≤
      2 / s * ((1 + L * dist u (z j)) ^ m₀)⁻¹ := by
    intro j hj
    have h1 := (hJ j hj).trans (mul_le_mul_of_nonneg_left
      (geoDist_le_two_mul_dist u (z j)) (Nat.cast_nonneg L))
    have h2 : s / 2 ≤ 1 + L * dist u (z j) := by linarith
    have h3 : (1 + L * dist u (z j))⁻¹ ≤ 2 / s := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) h2
    rw [pow_succ, mul_inv, mul_comm]
    gcongr
  calc ∑ j ∈ J, ((1 + L * dist u (z j)) ^ (m₀ + 1))⁻¹
      ≤ ∑ j ∈ J, 2 / s * ((1 + L * dist u (z j)) ^ m₀)⁻¹ := Finset.sum_le_sum hterm
    _ ≤ ∑ j, 2 / s * ((1 + L * dist u (z j)) ^ m₀)⁻¹ :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
    _ = 2 / s * ∑ j, ((1 + L * dist u (z j)) ^ m₀)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 / s * A := by
        gcongr
        exact hA' L n z hz u
    _ = 2 * A / s := by ring

/-- The weighted integrand `|Q|^p (1 + L |u - v|)^{-m}` is integrable. -/
private theorem integrable_norm_rpow_mul {p : ℝ} (hp : 0 ≤ p) (m L : ℕ) (Q : C(Sph d, ℂ))
    (u : Sph d) :
    Integrable (fun v ↦ ‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) (surface d) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  refine ((map_continuous Q).norm.rpow_const fun _ ↦ Or.inr hp).mul ?_
  exact (by fun_prop : Continuous fun v ↦ (1 + L * dist u v) ^ m).inv₀
    fun v ↦ by positivity

/-- Pointwise bound of `|Q|^p`, `p > 0`, by an average with a weight that decays. -/
theorem exists_norm_rpow_le_integral (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ Q ∈ polySpace d L, ∀ u : Sph d,
      ‖Q u‖ ^ p ≤ C * dimPoly d L *
        ∫ v, ‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹ ∂(surface d) := by
  obtain ⟨D, hD⟩ := exists_mDoubling_surface hd
  obtain ⟨A, hA⟩ := exists_peak_mul_le hd hp D m
  obtain ⟨c, C, hc, hball⟩ := exists_surface_ball_bounds hd
  obtain ⟨c₁, C₁, hc₁, -, hdim⟩ := exists_dimPoly_bounds hd
  have : (0 : ℝ) < c := by exact_mod_cast hc
  set S : ℝ := (surface d).real univ with hS
  have hS0 : 0 < S := surface_real_univ_pos d
  refine ⟨A / (c * c₁) + S⁻¹, by positivity, fun L Q hQ u ↦ ?_⟩
  set I := ∫ v, ‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹ ∂(surface d) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v ↦ by positivity
  have hπ : (1 : ℝ) ≤ dimPoly d L := by exact_mod_cast dimPoly_pos d L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨a, ha⟩ := exists_eq_const_of_mem_polySpace_zero hQ
    have h1 : I = S * ‖Q u‖ ^ p := by
      simp [hI, hS, ha]
    have h2 : ‖Q u‖ ^ p = S⁻¹ * 1 * I := by
      rw [h1]
      field_simp
    rw [h2]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  have : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨J, -, hJu, -, hJ⟩ := hA (surface d) hD L hL u
  have h1 : ‖Q u‖ ≤ ‖Q * J‖ := by
    have := (Q * J).norm_coe_le_norm u
    rwa [mul_apply, hJu, mul_one] at this
  have h2 : ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂(surface d) =
      ENNReal.ofReal I := by
    rw [hI, ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_mul hp.le m L Q u)
      (ae_of_all _ fun v ↦ by positivity)]
    refine lintegral_congr fun v ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have h3 : ‖Q u‖ ^ p * (c * (1 / L) ^ d) ≤ A * I := by
    have h4 : ENNReal.ofReal (‖Q u‖ ^ p * (c * (1 / L) ^ d)) ≤ ENNReal.ofReal (A * I) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul c.coe_nonneg,
        ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
        ← h2, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      refine le_trans ?_ (hJ Q hQ)
      gcongr
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h1
      · exact (hball u _ hs hs2).1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have h5 : c₁ * (L : ℝ) ^ d ≤ dimPoly d L := by
    refine le_trans ?_ (hdim L).1
    gcongr
    linarith
  have h6 : ‖Q u‖ ^ p ≤ A / (c * c₁) * (c₁ * (L : ℝ) ^ d) * I := by
    have h7 : A / (c * c₁) * (c₁ * (L : ℝ) ^ d) * I = A * I / (c * (1 / L) ^ d) := by
      rw [one_div, inv_pow]
      field_simp
    rw [h7, le_div_iff₀ (by positivity)]
    exact h3
  refine h6.trans ?_
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- Nikolskii's inequality `‖Q‖_∞^p ≤ C π_L ∫ |Q|^p dσ`. -/
theorem exists_norm_rpow_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ Q ∈ polySpace d L,
      ‖Q‖ ^ p ≤ C * dimPoly d L * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by
  obtain ⟨C, hC, h⟩ := exists_norm_rpow_le_integral hd hp 0
  refine ⟨C, hC, fun L Q hQ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_norm_eq Q
  simpa [hu] using h L Q hQ u

/-- **The Plancherel–Pólya inequality** for separated points. -/
theorem exists_plancherelPolya (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ Q ∈ polySpace d L,
      ∑ j, ‖Q (z j)‖ ^ p ≤ C * dimPoly d L * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by
  obtain ⟨m₀, h⟩ := exists_sum_kernel_le hd
  obtain ⟨A, hA, hA'⟩ := h δ hδ
  obtain ⟨C, hC, hC'⟩ := exists_norm_rpow_le_integral hd hp m₀
  refine ⟨C * A, by positivity, fun L n z hz Q hQ ↦ ?_⟩
  have hint : ∀ j, Integrable (fun v ↦ ‖Q v‖ ^ p * ((1 + L * dist (z j) v) ^ m₀)⁻¹)
      (surface d) := fun j ↦ integrable_norm_rpow_mul hp.le m₀ L Q (z j)
  have hQint : Integrable (fun v ↦ ‖Q v‖ ^ p) (surface d) := by
    obtain ⟨u⟩ := nonempty_sph d
    simpa using integrable_norm_rpow_mul hp.le 0 L Q u
  have hle : ∑ j, ∫ v, ‖Q v‖ ^ p * ((1 + L * dist (z j) v) ^ m₀)⁻¹ ∂(surface d) ≤
      A * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by
    rw [← integral_finsetSum _ fun j _ ↦ hint j, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint j) (hQint.const_mul A) fun v ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, mul_comm A]
    gcongr
    simp_rw [dist_comm _ v]
    exact hA' L n z hz v
  calc ∑ j, ‖Q (z j)‖ ^ p
      ≤ ∑ j, C * dimPoly d L *
          ∫ v, ‖Q v‖ ^ p * ((1 + L * dist (z j) v) ^ m₀)⁻¹ ∂(surface d) :=
        Finset.sum_le_sum fun j _ ↦ hC' L Q hQ (z j)
    _ ≤ C * dimPoly d L * (A * ∫ v, ‖Q v‖ ^ p ∂(surface d)) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = C * A * dimPoly d L * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by ring

end FeketeSphere
