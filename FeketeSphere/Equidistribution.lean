/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Densities

/-!
# Equidistribution of Fekete points (M11)

Theorem 3.3 of J. Marzo and J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*. The
density inequalities at the scale `α/L` are averaged over a fixed cap (the convolution of the paper,
here by Fubini on `𝕊^d × 𝕊^d`) and give `μ_L(B(z, r)) → σ̃(B(z, r))`, using that the measure of thin
annuli is small for a uniformly separated array. The convergence on all caps implies the weak-*
convergence, which the paper quotes from Blümlinger.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FeketeSphere

variable {d : ℕ}

/-- `μ_L(s) = #{j | z_{L,j} ∈ s} / π_L`. -/
private theorem empirical_real_apply (Z : TriangularArray d) (L : ℕ) {s : Set (Sph d)}
    (hs : MeasurableSet s) :
    (Z.empirical L).real s = Nat.card {j // Z.pt L j ∈ s} / dimPoly d L := by
  classical
  have h : ∑ j, Measure.dirac (Z.pt L j) s = Nat.card {j // Z.pt L j ∈ s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Measure.dirac_apply' _ hs, indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [measureReal_def, TriangularArray.empirical, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, h, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- The measures `μ_L` of an array of Fekete points are probability measures. -/
theorem IsFeketeArray.isProbabilityMeasure_empirical {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) (L : ℕ) : IsProbabilityMeasure (Z.empirical L) := by
  refine ⟨?_⟩
  rw [TriangularArray.empirical, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  rw [(hZ L).card_eq]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (dimPoly_pos d L).ne')
    (ENNReal.natCast_ne_top _)

/-- `μ_L(B(z, r)) = #(𝒵(L) ∩ B(z, r)) / π_L`. -/
theorem empirical_real_cap (Z : TriangularArray d) (L : ℕ) (z : Sph d) (r : ℝ) :
    (Z.empirical L).real (cap z r) = Z.count L z r / dimPoly d L := by
  exact empirical_real_apply Z L (isOpen_cap z r).measurableSet

/-- `∫ f dμ_L = π_L⁻¹ ∑_j f(z_{L,j})`. -/
theorem integral_empirical (Z : TriangularArray d) (L : ℕ) (f : C(Sph d, ℂ)) :
    ∫ u, f u ∂(Z.empirical L) = 1 / (dimPoly d L : ℂ) * ∑ j, f (Z.pt L j) := by
  have hf : ∀ j ∈ Finset.univ, Integrable f (Measure.dirac (Z.pt L j)) := fun _ _ ↦
    Continuous.integrable_of_compactSpace f.continuous
  rw [TriangularArray.empirical, integral_smul_measure, integral_finsetSum_measure hf]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, one_div]

/-- The convolution argument, lower bound: if `μ(B(v, ρ)) ≥ a σ̃(B(v, ρ))` for all `v`, then
`μ(B(z, r + ρ)) ≥ a σ̃(B(z, r))`. -/
theorem mul_cap_le_of_forall_cap (μ : Measure (Sph d)) [IsFiniteMeasure μ] {a ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ v, a * (normSurface d).real (cap v ρ) ≤ μ.real (cap v ρ)) (z : Sph d)
    (r : ℝ) : a * (normSurface d).real (cap z r) ≤ μ.real (cap z (r + ρ)) := by
  set s := (normSurface d).real (cap z ρ)
  have hs : 0 < s := normSurface_cap_pos z hρ
  have hE : MeasurableSet {x : Sph d × Sph d | geoDist x.1 x.2 < ρ ∧ geoDist z x.1 < r} :=
    ((isOpen_lt continuous_geoDist_prod continuous_const).inter
      (isOpen_lt ((continuous_geoDist z).comp continuous_fst) continuous_const)).measurableSet
  set E := {x : Sph d × Sph d | geoDist x.1 x.2 < ρ ∧ geoDist z x.1 < r}
  have h1 : ((normSurface d).prod μ) E = ∫⁻ v in cap z r, μ (cap v ρ) ∂(normSurface d) := by
    rw [Measure.prod_apply hE, ← lintegral_indicator (isOpen_cap z r).measurableSet]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ cap z r
    · rw [indicator_of_mem hv]
      congr 1; ext w; exact and_iff_left hv
    · rw [indicator_of_notMem hv]
      convert measure_empty (μ := μ)
      ext w; simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun _ ↦ hv
  have h2 : ((normSurface d).prod μ) E ≤ ENNReal.ofReal s * μ (cap z (r + ρ)) := by
    rw [Measure.prod_apply_symm hE, ← setLIntegral_const,
      ← lintegral_indicator (isOpen_cap z _).measurableSet]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ cap z (r + ρ)
    · rw [indicator_of_mem hw, show s = _ from normSurface_cap_eq z w ρ, ofReal_measureReal]
      refine measure_mono fun v hv ↦ ?_
      exact (geoDist_comm w v).trans_lt hv.1
    · rw [indicator_of_notMem hw, nonpos_iff_eq_zero]
      convert measure_empty (μ := normSurface d)
      ext v; simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h3 h4
      exact hw ((geoDist_triangle z v w).trans_lt (add_lt_add h4 h3))
  rcases le_or_gt a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha measureReal_nonneg).trans measureReal_nonneg
  have h3 : ENNReal.ofReal (a * s) * normSurface d (cap z r) ≤
      ENNReal.ofReal s * μ (cap z (r + ρ)) := by
    rw [← setLIntegral_const]
    refine (lintegral_mono fun v ↦ ?_).trans (h1.symm.trans_le h2)
    rw [show s = _ from normSurface_cap_eq z v ρ, ← ofReal_measureReal (μ := μ)]
    exact ENNReal.ofReal_le_ofReal (h v)
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := normSurface d),
    ← ENNReal.ofReal_mul (mul_pos ha hs).le, ← ENNReal.ofReal_mul hs.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs.le measureReal_nonneg)] at h3
  exact le_of_mul_le_mul_left (by linarith) hs

/-- The convolution argument, upper bound: if `μ(B(v, ρ)) ≤ a σ̃(B(v, ρ))` for all `v`, then
`μ(B(z, r)) ≤ a σ̃(B(z, r + ρ))`. -/
theorem cap_le_mul_of_forall_cap (μ : Measure (Sph d)) [IsFiniteMeasure μ] {a ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ v, μ.real (cap v ρ) ≤ a * (normSurface d).real (cap v ρ)) (z : Sph d)
    (r : ℝ) : μ.real (cap z r) ≤ a * (normSurface d).real (cap z (r + ρ)) := by
  set s := (normSurface d).real (cap z ρ) with hs_def
  have hs : 0 < s := normSurface_cap_pos z hρ
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h z)) hs
  have hE : MeasurableSet {x : Sph d × Sph d | geoDist x.1 x.2 < ρ ∧ geoDist z x.2 < r} :=
    ((isOpen_lt continuous_geoDist_prod continuous_const).inter
      (isOpen_lt ((continuous_geoDist z).comp continuous_snd) continuous_const)).measurableSet
  set E := {x : Sph d × Sph d | geoDist x.1 x.2 < ρ ∧ geoDist z x.2 < r}
  have h1 : ENNReal.ofReal s * μ (cap z r) ≤ ((normSurface d).prod μ) E := by
    rw [Measure.prod_apply_symm hE, ← setLIntegral_const,
      ← lintegral_indicator (isOpen_cap z _).measurableSet]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ cap z r
    · rw [indicator_of_mem hw, hs_def, normSurface_cap_eq z w ρ, ofReal_measureReal]
      refine measure_mono fun v hv ↦ ?_
      exact ⟨(geoDist_comm v w).trans_lt hv, hw⟩
    · rw [indicator_of_notMem hw]
      exact zero_le
  have h2 : ((normSurface d).prod μ) E ≤
      ∫⁻ v in cap z (r + ρ), μ (cap v ρ) ∂(normSurface d) := by
    rw [Measure.prod_apply hE, ← lintegral_indicator (isOpen_cap z _).measurableSet]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ cap z (r + ρ)
    · rw [indicator_of_mem hv]
      exact measure_mono fun w hw ↦ hw.1
    · rw [indicator_of_notMem hv, nonpos_iff_eq_zero]
      convert measure_empty (μ := μ)
      ext w; simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h3 h4
      exact hv ((geoDist_triangle z w v).trans_lt (add_lt_add h4 ((geoDist_comm w v).trans_lt h3)))
  have h3 : ENNReal.ofReal s * μ (cap z r) ≤
      ENNReal.ofReal (a * s) * normSurface d (cap z (r + ρ)) := by
    refine (h1.trans h2).trans ?_
    rw [← setLIntegral_const]
    refine lintegral_mono fun v ↦ ?_
    rw [hs_def, normSurface_cap_eq z v ρ, ← ofReal_measureReal (μ := μ)]
    exact ENNReal.ofReal_le_ofReal (h v)
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := normSurface d),
    ← ENNReal.ofReal_mul (mul_nonneg ha hs.le), ← ENNReal.ofReal_mul hs.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg ha hs.le) measureReal_nonneg)] at h3
  exact le_of_mul_le_mul_left (by linarith) hs

/-- Disjoint caps of radius `h ≤ ρ` centred in the annulus `B(z, r + ρ) ∖ B(z, r - ρ)` have total
measure at most that of the annulus of width `2ρ` on each side. -/
private theorem sum_cap_le_annulus {ι : Type*} {S : Finset ι} {w : ι → Sph d} {z : Sph d}
    {r ρ h : ℝ} (hρ : 0 ≤ ρ) (hhρ : h ≤ ρ)
    (hsep : (S : Set ι).Pairwise fun j k ↦ h + h ≤ geoDist (w j) (w k))
    (hmem : ∀ j ∈ S, w j ∈ cap z (r + ρ) \ cap z (r - ρ)) :
    ∑ j ∈ S, (normSurface d).real (cap (w j) h) ≤
      (normSurface d).real (cap z (r + 2 * ρ)) - (normSurface d).real (cap z (r - 2 * ρ)) := by
  have hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ cap (w j) h := by
    intro j hj k hk hjk
    refine Set.disjoint_left.2 fun v hvj hvk ↦ ?_
    have h1 := (hsep hj hk hjk).trans (geoDist_triangle (w j) v (w k))
    rw [geoDist_comm v] at h1
    exact absurd h1 (not_le.2 (add_lt_add hvj hvk))
  have hsub : (⋃ j ∈ S, cap (w j) h) ⊆ cap z (r + 2 * ρ) \ cap z (r - 2 * ρ) := by
    refine iUnion₂_subset fun j hj v hv ↦ ?_
    obtain ⟨h1, h2⟩ := hmem j hj
    change geoDist z (w j) < r + ρ at h1
    change ¬geoDist z (w j) < r - ρ at h2
    change geoDist (w j) v < h at hv
    refine ⟨?_, fun h3 ↦ h2 ?_⟩
    · change geoDist z v < r + 2 * ρ
      linarith [geoDist_triangle z (w j) v]
    · change geoDist z v < r - 2 * ρ at h3
      linarith [geoDist_triangle z v (w j), geoDist_comm v (w j)]
  have hmono : cap z (r - 2 * ρ) ⊆ cap z (r + 2 * ρ) := fun v hv ↦
    lt_of_lt_of_le (b := r - 2 * ρ) hv (by linarith)
  rw [← measureReal_biUnion_finset hdisj fun j _ ↦ (isOpen_cap _ h).measurableSet,
    ← measureReal_sdiff hmono (isOpen_cap z _).measurableSet]
  exact measureReal_mono hsub

/-- For a uniformly separated array the measure `μ_L` of the annuli
`B(z, r + ρ) ∖ B(z, r - ρ)` tends to `0` when `L → ∞` and `ρ → 0`, uniformly in `z`. -/
theorem UniformlySeparated.exists_empirical_annulus_le (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : UniformlySeparated Z) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (Z.empirical L).real (cap z (r + ρ) \ cap z (r - ρ)) ≤ ε := by
  classical
  obtain ⟨ε₀, hε₀, hsep⟩ := hZ
  obtain ⟨c, _, hc, _, hcap⟩ := exists_normSurface_cap_bounds hd
  obtain ⟨c', _, hc', _, hdim⟩ := exists_dimPoly_bounds hd
  set K := c * c' * (ε₀ / 2) ^ d with hK_def
  have hK : 0 < K := mul_pos (mul_pos hc hc') (pow_pos (half_pos hε₀) d)
  let z₀ : Sph d := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1
    (continuousAt_normSurface_cap hd z₀ hr) (ε * K / 2) (half_pos (mul_pos hε hK))
  refine ⟨δ / 4, by linarith, ?_⟩
  set ρ := δ / 4 with hρ_def
  have hρ : 0 < ρ := by linarith
  have hsmall : (normSurface d).real (cap z₀ (r + 2 * ρ)) -
      (normSurface d).real (cap z₀ (r - 2 * ρ)) ≤ ε * K := by
    have h1 := hcont (x := r + 2 * ρ) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h2 := hcont (x := r - 2 * ρ) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith [h1.2, h2.1]
  have hmin : 0 < min ρ 4 := lt_min hρ (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ε₀ / min ρ 4)] with L hL z
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  set h := ε₀ / (2 * (L + 1)) with hh_def
  have hh : 0 < h := div_pos hε₀ (mul_pos two_pos hL1)
  have hhmin : h ≤ min ρ 4 := by
    rw [div_le_iff₀ hmin] at hL
    rw [hh_def, div_le_iff₀ (mul_pos two_pos hL1)]
    nlinarith
  have hhρ : h ≤ ρ := hhmin.trans (min_le_left _ _)
  have hh4 : h ≤ 4 := hhmin.trans (min_le_right _ _)
  rw [empirical_real_apply Z L
      ((isOpen_cap z _).measurableSet.diff (isOpen_cap z _).measurableSet),
    div_le_iff₀ (Nat.cast_pos.2 (dimPoly_pos d L)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  set S := Finset.univ.filter fun j ↦ Z.pt L j ∈ cap z (r + ρ) \ cap z (r - ρ)
  have hsum : (S.card : ℝ) * (c * h ^ d) ≤ ε * K := by
    have h2h : h + h = ε₀ / (L + 1) := by rw [hh_def]; field_simp; ring
    have hann := sum_cap_le_annulus (S := S) (w := Z.pt L) (z := z) (r := r) hρ.le hhρ
      (fun j _ k _ hjk ↦ h2h.le.trans (hsep L j k hjk)) fun j hj ↦ (Finset.mem_filter.1 hj).2
    rw [normSurface_cap_eq z z₀, normSurface_cap_eq z z₀ (r - 2 * ρ)] at hann
    calc (S.card : ℝ) * (c * h ^ d) = ∑ _ ∈ S, c * h ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (normSurface d).real (cap (Z.pt L j) h) :=
          Finset.sum_le_sum fun j _ ↦ (hcap _ h hh hh4).1
      _ ≤ ε * K := hann.trans hsmall
  have hKh : c * h ^ d * (c' * ((L : ℝ) + 1) ^ d) = K := by
    have : h * (L + 1) = ε₀ / 2 := by rw [hh_def]; field_simp
    rw [hK_def, ← this, mul_pow]; ring
  refine le_of_mul_le_mul_right ?_ hK
  calc (S.card : ℝ) * K = S.card * (c * h ^ d) * (c' * ((L : ℝ) + 1) ^ d) := by
        rw [← hKh]; ring
    _ ≤ ε * K * dimPoly d L :=
        mul_le_mul hsum (hdim L).1 (mul_nonneg hc'.le (pow_nonneg hL1.le d))
          (mul_nonneg hε.le hK.le)
    _ = ε * dimPoly d L * K := by ring

/-- `μ_L(B(z, r)) → σ̃(B(z, r))` for every spherical cap. -/
theorem IsFeketeArray.tendsto_empirical_cap (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) (z : Sph d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L ↦ (Z.empirical L).real (cap z r)) atTop
      (𝓝 ((normSurface d).real (cap z r))) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  obtain ⟨ρ, hρ, hann⟩ :=
    (hZ.uniformlySeparated hd).exists_empirical_annulus_le hd hr (half_pos hε)
  -- the two density inequalities of the paper, from Theorems 2.1, 2.3 and 3.2
  obtain ⟨hlower, hupper⟩ := hZ.density_eq_one hd
  obtain ⟨α₁, h₁⟩ := (le_lowerDensity_iff Z (a := 1)).1 (by simp [hlower]) (ε / 2) (half_pos hε)
  obtain ⟨α₂, h₂⟩ :=
    (upperDensity_le_iff Z zero_le_one).1 (by simp [hupper]) (ε / 2) (half_pos hε)
  obtain ⟨α, hα₁, hα₂, hα⟩ : ∃ α, α₁ ≤ α ∧ α₂ ≤ α ∧ 0 < α :=
    ⟨max (max α₁ α₂) 1, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), one_pos.trans_le (le_max_right _ _)⟩
  filter_upwards [hann, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (α / ρ), h₁ α hα₁, h₂ α hα₂]
    with L hL hL1 hLρ hlo hup
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL1
  have hαL : 0 < α / L := div_pos hα hL0
  have hαρ : α / L ≤ ρ := by
    rw [div_le_iff₀ hρ] at hLρ
    rw [div_le_iff₀ hL0]
    linarith
  have := hZ.isProbabilityMeasure_empirical L
  have hπ : (0 : ℝ) < dimPoly d L := Nat.cast_pos.2 (dimPoly_pos d L)
  have hb : ∀ v, (1 - ε / 2) * (normSurface d).real (cap v (α / L)) ≤
      (Z.empirical L).real (cap v (α / L)) ∧ (Z.empirical L).real (cap v (α / L)) ≤
        (1 + ε / 2) * (normSurface d).real (cap v (α / L)) := fun v ↦ by
    rw [empirical_real_cap, le_div_iff₀ hπ, div_le_iff₀ hπ]
    exact ⟨by linarith [hlo v], by linarith [hup v]⟩
  have hlow := mul_cap_le_of_forall_cap (Z.empirical L) hαL (fun v ↦ (hb v).1) z r
  have hupp := cap_le_mul_of_forall_cap (Z.empirical L) hαL (fun v ↦ (hb v).2) z (r - α / L)
  rw [sub_add_cancel] at hupp
  have hmono : ∀ a b : ℝ, a ≤ b → (Z.empirical L).real (cap z a) ≤
      (Z.empirical L).real (cap z b) := fun a b hab ↦
    measureReal_mono fun w hw ↦ lt_of_lt_of_le (b := a) hw hab
  have h1 := hmono (r - α / L) r (by linarith)
  have h2 := hmono r (r + α / L) (by linarith)
  have h3 : (Z.empirical L).real (cap z (r + α / L)) ≤
      (Z.empirical L).real (cap z (r - α / L)) + ε / 2 := by
    have hsub : cap z (r + α / L) ⊆
        cap z (r - α / L) ∪ (cap z (r + ρ) \ cap z (r - ρ)) := by
      intro w hw
      change geoDist z w < r + α / L at hw
      by_cases h : geoDist z w < r - α / L
      · exact Or.inl h
      · refine Or.inr ⟨?_, fun h' ↦ h ?_⟩
        · change geoDist z w < r + ρ
          linarith
        · change geoDist z w < r - ρ at h'
          linarith
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (hL z)))
  have hs1 : (normSurface d).real (cap z r) ≤ 1 := measureReal_le_one
  have hεs := mul_le_mul_of_nonneg_left hs1 (half_pos hε).le
  rw [mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Fubini for the averages of `f` over the caps of radius `r`:
`∫ (∫_{B(u,r)} f dσ̃) dν(u) = ∫ ν(B(v,r)) f(v) dσ̃(v)`. -/
private theorem integral_setIntegral_cap (ν : Measure (Sph d)) [IsFiniteMeasure ν]
    (f : C(Sph d, ℂ)) (r : ℝ) :
    Integrable (fun u ↦ ∫ v in cap u r, f v ∂(normSurface d)) ν ∧
      ∫ u, (∫ v in cap u r, f v ∂(normSurface d)) ∂ν =
        ∫ v, ν.real (cap v r) • f v ∂(normSurface d) := by
  have hE : MeasurableSet {x : Sph d × Sph d | geoDist x.1 x.2 < r} :=
    (isOpen_lt continuous_geoDist_prod continuous_const).measurableSet
  set G : Sph d × Sph d → ℂ := {x | geoDist x.1 x.2 < r}.indicator fun x ↦ f x.2 with hG_def
  have hG : Integrable G (ν.prod (normSurface d)) :=
    ((f.continuous.comp continuous_snd).integrable_of_compactSpace).indicator hE
  have h1 : ∀ u, ∫ v, G (u, v) ∂(normSurface d) = ∫ v in cap u r, f v ∂(normSurface d) :=
    fun u ↦ integral_indicator (isOpen_cap u r).measurableSet
  have h2 : ∀ v, ∫ u, G (u, v) ∂ν = ν.real (cap v r) • f v := by
    intro v
    have : (fun u ↦ G (u, v)) = (cap v r).indicator fun _ ↦ f v := by
      funext u
      have hiff : (u, v) ∈ {x : Sph d × Sph d | geoDist x.1 x.2 < r} ↔ u ∈ cap v r := by
        change geoDist u v < r ↔ geoDist v u < r
        rw [geoDist_comm]
      by_cases hu : u ∈ cap v r
      · rw [indicator_of_mem hu, hG_def, indicator_of_mem (hiff.2 hu)]
      · rw [indicator_of_notMem hu, hG_def, indicator_of_notMem (mt hiff.1 hu)]
    rw [this, integral_indicator_const _ (isOpen_cap v r).measurableSet]
  refine ⟨hG.integral_prod_left.congr (Eventually.of_forall h1), ?_⟩
  simp only [← h1, ← h2]
  exact integral_integral_swap hG

/-- **Blümlinger**: the convergence on all the spherical caps implies the weak-* convergence. -/
theorem tendsto_integral_of_tendsto_cap {μ : ℕ → Measure (Sph d)}
    (hμ : ∀ L, IsProbabilityMeasure (μ L))
    (h : ∀ (z : Sph d) (r : ℝ), 0 < r →
      Tendsto (fun L ↦ (μ L).real (cap z r)) atTop (𝓝 ((normSurface d).real (cap z r))))
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ ∫ u, f u ∂(μ L)) atTop (𝓝 (∫ u, f u ∂(normSurface d))) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by linarith)
  have := hμ 0
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure (μ 0)
  set s := (normSurface d).real (cap z₀ r) with hs_def
  have hs : 0 < s := normSurface_cap_pos z₀ hr
  set F : Sph d → ℂ := fun u ↦ ∫ v in cap u r, f v ∂(normSurface d)
  have hf (ν : Measure (Sph d)) [IsFiniteMeasure ν] : Integrable f ν :=
    Continuous.integrable_of_compactSpace f.continuous
  have hswap (ν : Measure (Sph d)) [IsProbabilityMeasure ν] :=
    integral_setIntegral_cap ν f r
  -- `F` is close to `s f`
  have hclose : ∀ u, ‖s • f u - F u‖ ≤ ε / 3 * s := by
    intro u
    have hsu : (normSurface d).real (cap u r) = s := normSurface_cap_eq u z₀ r
    have h1 : F u - s • f u = ∫ v in cap u r, (f v - f u) ∂(normSurface d) := by
      rw [integral_sub (hf _) (integrable_const _), setIntegral_const, hsu]
    rw [norm_sub_rev, h1, ← hsu]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun v hv ↦ ?_
    rw [← dist_eq_norm]
    refine (huc ?_).le
    rw [dist_comm]
    exact (dist_le_geoDist u v).trans_lt hv
  have hlim : Tendsto (fun L ↦ ∫ u, F u ∂(μ L)) atTop (𝓝 (s • ∫ u, f u ∂(normSurface d))) := by
    have h1 : ∀ L, ∫ u, F u ∂(μ L) = ∫ v, (μ L).real (cap v r) • f v ∂(normSurface d) :=
      fun L ↦ by
        have := hμ L
        exact (hswap (μ L)).2
    simp only [h1, ← integral_smul]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun L ↦ ?_)
      (integrable_const _) (fun L ↦ Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall fun v ↦ ?_)
    · have := hμ L
      have hE : MeasurableSet {x : Sph d × Sph d | geoDist x.1 x.2 < r} :=
        (isOpen_lt continuous_geoDist_prod continuous_const).measurableSet
      exact ((measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable).smul
        f.continuous.aestronglyMeasurable
    · have := hμ L
      rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one).trans (f.norm_coe_le_norm v)
    · rw [hs_def, normSurface_cap_eq z₀ v r]
      exact (h v r hr).smul_const (f v)
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 3 * s) (mul_pos (by linarith) hs)] with L hL
  have := hμ L
  have h1 : ‖s • ∫ u, f u ∂(μ L) - ∫ u, F u ∂(μ L)‖ ≤ ε / 3 * s := by
    rw [← integral_smul, ← integral_sub (by exact (hf _).smul s) (hswap (μ L)).1]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hclose)).trans_eq ?_
    rw [probReal_univ, mul_one]
  rw [mem_closedBall, dist_eq_norm]
  rw [dist_eq_norm] at hL
  have h2 := norm_sub_le_norm_sub_add_norm_sub (s • ∫ u, f u ∂(μ L)) (∫ u, F u ∂(μ L))
    (s • ∫ u, f u ∂(normSurface d))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le] at h2
  refine le_of_mul_le_mul_left ?_ hs
  nlinarith [mul_pos hε hs]

/-- **Theorem 3.3.** For an array of Fekete points the measures `μ_L = π_L⁻¹ ∑_j δ_{z_{L,j}}`
converge in the weak-* topology to the normalized surface measure of `𝕊^d`. -/
theorem theorem3_3 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ ∫ u, f u ∂(Z.empirical L)) atTop (𝓝 (∫ u, f u ∂(normSurface d))) := by
  exact tendsto_integral_of_tendsto_cap (fun L ↦ hZ.isProbabilityMeasure_empirical L)
    (fun z _ hr ↦ hZ.tendsto_empirical_cap hd z hr) f

/-- **Theorem 3.3**, as the last formula of its proof:
`π_L⁻¹ ∑_j f(z_{L,j}) → σ(𝕊^d)⁻¹ ∫ f dσ`. -/
theorem theorem3_3_sum (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ 1 / (dimPoly d L : ℂ) * ∑ j, f (Z.pt L j)) atTop
      (𝓝 (1 / ((surface d).real univ : ℂ) * ∫ u, f u ∂(surface d))) := by
  have h : 1 / ((surface d).real univ : ℂ) * ∫ u, f u ∂(surface d) =
      ∫ u, f u ∂(normSurface d) := by
    rw [normSurface, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      Complex.real_smul, Complex.ofReal_inv, one_div]
  rw [h]
  exact (theorem3_3 hd hZ f).congr fun L ↦ integral_empirical Z L f

end FeketeSphere
