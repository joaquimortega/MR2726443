/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.FeketeArrays
public import FeketeSphere.Sphere.Peak

/-!
# Comparison of sampling and interpolating sets (M09)

The tools for the density theorem (Theorem 3.2 of the paper, quoted there from J. Marzo, J. Funct.
Anal. 250 (2007), Theorem 1.6). The proof here is not the one of Marzo, with concentration
operators. It compares the number of points of two sets in concentric caps (`exists_card_le`): if
`w` has Lagrange functions in `Π_M` that decay away from the nodes, and the values at the points `z`
control the supremum norm of `Π_M`, then `#(w ∩ B(u, r)) ≤ #(z ∩ B(u, r + s/L))` with `s` uniform.
One of the two sets is a set of Fekete points, which has both properties up to a small change of the
degree, moved by an isometry.

## Implementation notes

* The localized Lagrange functions of Fekete points and of interpolating arrays are obtained from
  one private lemma, `exists_hasLocalizedLagrange_of_bounded`.
* The bounds for the Lagrange functions of an interpolating array are obtained by contradiction,
  with the infimum of the supremum norm (Nikolskii is applied before comparing the generations).
* SIMPLIFICATION: the sampling property of MZ arrays uses the left MZ inequality for the peak
  polynomial itself, so that no separation is needed. NOTEBOOK: the separation assumed in
  Theorem 3.2 of the paper is superfluous.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FeketeSphere

variable {d : ℕ}

/-- The values at the points `z_j` control the supremum norm of `Π_M`. -/
def IsSupSampling (C : ℝ) (M : ℕ) {n : ℕ} (z : Fin n → Sph d) : Prop :=
  ∀ f ∈ polySpace d M, ‖f‖ ≤ C * ⨆ j, ‖f (z j)‖

/-- The points `w_i` have Lagrange functions in `Π_M` with decay of order `m` at the scale `1/L`. -/
def HasLocalizedLagrange (C : ℝ) (m L M : ℕ) {n : ℕ} (w : Fin n → Sph d) : Prop :=
  ∃ F : Fin n → C(Sph d, ℂ), (∀ i, F i ∈ polySpace d M) ∧
    (∀ i j, F i (w j) = if i = j then 1 else 0) ∧
    ∀ i u, ‖F i u‖ * (1 + L * dist u (w i)) ^ m ≤ C

/-- **Comparison.** -/
theorem exists_card_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ C₁ C₂ δ : ℝ, 0 < δ → ∃ s : ℝ, 0 < s ∧
    ∀ L M : ℕ, 1 ≤ L → ∀ (n n' : ℕ) (w : Fin n → Sph d) (z : Fin n' → Sph d), IsSepAt δ L w →
      HasLocalizedLagrange C₁ m₀ L M w → IsSupSampling C₂ M z → ∀ (u : Sph d) (r : ℝ),
        Nat.card {j // w j ∈ cap u r} ≤ Nat.card {j // z j ∈ cap u (r + s / L)} := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_sum_kernel_far_le hd
  refine ⟨m₀, fun C₁ C₂ δ hδ ↦ ?_⟩
  obtain ⟨A, hA, hfar⟩ := hm₀ δ hδ
  set K₁ := max C₁ 1
  set K₂ := max C₂ 1
  have : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K₂ * K₁ * A + 1, by positivity, fun L M hL n n' w z hsep ⟨F, hFm, hFw, hFd⟩ hz u r ↦ ?_⟩
  set s := K₂ * K₁ * A + 1
  have hs : 0 < s := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra hcon
  push Not at hcon
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcon
  let T : ({i // w i ∈ cap u r} → ℂ) →ₗ[ℂ] ({j // z j ∈ cap u (r + s / L)} → ℂ) :=
    { toFun := fun c j ↦ ∑ i, c i * F i (z j)
      map_add' := fun c c' ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨c, hcT, hc0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simpa using hcon))
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  have : Nonempty {i // w i ∈ cap u r} := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i ↦ ‖c i‖
  have hc1 : 0 < ‖c i₁‖ := lt_of_lt_of_le (norm_pos_iff.2 hi₀) (hi₁ i₀)
  set f : C(Sph d, ℂ) := ∑ i, c i • F i with hf
  have hfm : f ∈ polySpace d M := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hFm i)
  have hfe : ∀ v, f v = ∑ i, c i * F i v := fun v ↦ by simp [hf]
  have hf1 : ‖c i₁‖ ≤ ‖f‖ := by
    refine le_trans (le_of_eq ?_) (f.norm_coe_le_norm (w i₁))
    rw [hfe]
    simp [hFw, Subtype.val_inj]
  have hval : ∀ j, ‖f (z j)‖ ≤ ‖c i₁‖ * (K₁ * (A / s)) := by
    intro j
    by_cases hj : z j ∈ cap u (r + s / L)
    · have h0 : f (z j) = 0 := by
        rw [hfe]
        exact congrFun (LinearMap.mem_ker.1 hcT) ⟨j, hj⟩
      rw [h0, norm_zero]
      positivity
    · have hge : r + s / L ≤ geoDist u (z j) := not_lt.1 hj
      have hdist : ∀ i : {i // w i ∈ cap u r}, s ≤ L * geoDist (z j) (w i) := by
        intro i
        have h1 : geoDist u (w i) < r := i.property
        have h2 := geoDist_triangle u (w i) (z j)
        rw [geoDist_comm (w i) (z j)] at h2
        have h3 : s / L ≤ geoDist (z j) (w i) := by linarith
        rwa [div_le_iff₀' hL0] at h3
      have hsum := hfar L n w hsep (z j) s hs (Finset.univ.filter fun i ↦ w i ∈ cap u r)
        (fun i hi ↦ hdist ⟨i, (Finset.mem_filter.1 hi).2⟩)
      have hsum' : ∑ i : {i // w i ∈ cap u r}, ((1 + L * dist (z j) (w i)) ^ m₀)⁻¹ ≤ A / s := by
        rw [Finset.sum_subtype (Finset.univ.filter fun i ↦ w i ∈ cap u r)
          (p := fun i ↦ w i ∈ cap u r) (by simp)] at hsum
        exact hsum
      rw [hfe]
      calc ‖∑ i, c i * F i (z j)‖ ≤ ∑ i, ‖c i * F i (z j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : {i // w i ∈ cap u r}, ‖c i₁‖ * (K₁ * ((1 + L * dist (z j) (w i)) ^ m₀)⁻¹) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul (hi₁ i) ?_ (norm_nonneg _) (norm_nonneg _)
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            exact (hFd i (z j)).trans (le_max_left _ _)
        _ = ‖c i₁‖ * (K₁ * ∑ i : {i // w i ∈ cap u r}, ((1 + L * dist (z j) (w i)) ^ m₀)⁻¹) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by gcongr
  have hsup : ⨆ j, ‖f (z j)‖ ≤ ‖c i₁‖ * (K₁ * (A / s)) := Real.iSup_le hval (by positivity)
  have hsup0 : 0 ≤ ⨆ j, ‖f (z j)‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have h1 : ‖c i₁‖ ≤ K₂ * (‖c i₁‖ * (K₁ * (A / s))) :=
    calc ‖c i₁‖ ≤ ‖f‖ := hf1
      _ ≤ C₂ * ⨆ j, ‖f (z j)‖ := hz f hfm
      _ ≤ K₂ * ⨆ j, ‖f (z j)‖ := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have h2 : K₂ * (‖c i₁‖ * (K₁ * (A / s))) = ‖c i₁‖ * ((K₂ * K₁ * A) / s) := by ring
  have h3 : (K₂ * K₁ * A) / s < 1 := (div_lt_one hs).2 (by linarith)
  nlinarith

/-- Uniformly bounded Lagrange functions in `Π_N`, multiplied by the peak polynomials of degree
`k`, are localized Lagrange functions in `Π_{N+k}` at the scale `1/L`, if `ηL ≤ k + 1`. -/
private theorem exists_hasLocalizedLagrange_of_bounded (hd : 1 ≤ d) (m : ℕ) {η : ℝ} (hη : 0 < η)
    (B : ℝ) : ∃ C : ℝ, ∀ L N k : ℕ, η * L ≤ k + 1 → ∀ (n : ℕ) (w : Fin n → Sph d)
      (f : Fin n → C(Sph d, ℂ)), (∀ i, f i ∈ polySpace d N) →
      (∀ i j, f i (w j) = if i = j then 1 else 0) → (∀ i, ‖f i‖ ≤ B) →
      HasLocalizedLagrange C m L (N + k) w := by
  obtain ⟨C₀, _, hpeak⟩ := exists_peak hd m
  refine ⟨max B 0 * ((1 + 2 / η) ^ m * C₀), fun L N k hk n w f hf hfw hfB ↦ ?_⟩
  choose J hJ hJ1 _ _ hJd using fun i ↦ hpeak k (w i)
  refine ⟨fun i ↦ f i * J i, fun i ↦ mul_mem_polySpace (hf i) (hJ i), fun i j ↦ ?_,
    fun i u ↦ ?_⟩
  · rw [mul_apply, hfw]
    split_ifs with h
    · rw [← h, hJ1, mul_one]
    · rw [zero_mul]
  have hx : dist u (w i) ≤ 2 := by
    refine (dist_le_norm_add_norm (u : EuclideanSpace ℝ (Fin (d + 1))) (w i)).trans ?_
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (w i)]
    norm_num
  have : 0 ≤ dist u (w i) := dist_nonneg
  have hLx : 1 + L * dist u (w i) ≤ (1 + 2 / η) * (1 + k * dist u (w i)) := by
    have h1 : (L : ℝ) ≤ (k + 1) / η := by rw [le_div_iff₀ hη]; linarith
    have h2 : (L : ℝ) * dist u (w i) ≤ (k + 1) / η * dist u (w i) := by gcongr
    have h3 : (k + 1) / η * dist u (w i) ≤ (k * dist u (w i) + 2) / η := by
      rw [div_mul_eq_mul_div]; gcongr; linarith
    have h4 : (1 + 2 / η) * (1 + k * dist u (w i)) =
        1 + k * dist u (w i) + (k * dist u (w i) + 2) / η + k * dist u (w i) / η := by ring
    have h5 : 0 ≤ (k : ℝ) * dist u (w i) / η := by positivity
    have h6 : 0 ≤ (k : ℝ) * dist u (w i) := by positivity
    linarith
  have hf1 : ‖f i u‖ ≤ max B 0 :=
    ((f i).norm_coe_le_norm u).trans ((hfB i).trans (le_max_left _ _))
  rw [mul_apply, norm_mul, mul_assoc]
  refine mul_le_mul hf1 ?_ (by positivity) (le_max_right _ _)
  calc ‖J i u‖ * (1 + L * dist u (w i)) ^ m
      ≤ ‖J i u‖ * ((1 + 2 / η) * (1 + k * dist u (w i))) ^ m := by gcongr
    _ = (1 + 2 / η) ^ m * (‖J i u‖ * (1 + k * dist u (w i)) ^ m) := by rw [mul_pow]; ring
    _ ≤ (1 + 2 / η) ^ m * C₀ := by gcongr; exact hJd i u

/-- Fekete points of degree `N` have localized Lagrange functions of degree `N + k`. -/
theorem exists_hasLocalizedLagrange_of_isFekete (hd : 1 ≤ d) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L N k : ℕ, η * L ≤ k + 1 → ∀ (n : ℕ) (w : Fin n → Sph d), IsFekete N w →
      HasLocalizedLagrange C m L (N + k) w := by
  obtain ⟨C, hC⟩ := exists_hasLocalizedLagrange_of_bounded hd m hη 1
  refine ⟨C, fun L N k hk n w hw ↦ ?_⟩
  obtain ⟨l, hl, hlw, hl1, -⟩ := hw.exists_lagrange
  exact hC L N k hk n w l hl hlw hl1

/-- The values at Fekete points of degree `N` control the supremum norm of `Π_M`, `M + k ≤ N`. -/
theorem exists_isSupSampling_of_isFekete (hd : 1 ≤ d) (K : ℝ) :
    ∃ C : ℝ, ∀ N k M : ℕ, (N : ℝ) ≤ K * (k + 1) → M + k ≤ N →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z → IsSupSampling C M z := by
  obtain ⟨C, -, hC⟩ := exists_norm_weightedSum_le hd K
  refine ⟨max C 0, fun N k M hK hMk n z hz f hf ↦ ?_⟩
  have hsup : 0 ≤ ⨆ j, ‖f (z j)‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine (ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) hsup)).2 fun u ↦ ?_
  obtain ⟨b, -⟩ := id hz
  rw [eq_weightedSum hMk b (hz.vandermonde_ne_zero b) hf u]
  refine (hC N k hK (by omega) n z hz b _ u).trans ?_
  gcongr
  exact le_max_left _ _

/-- The points of the generation `L` of an `L^p`-MZ array control the supremum norm of `Π_M`,
`M + k ≤ L`. -/
theorem IsMZ.exists_isSupSampling (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsMZ p Z) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L M k : ℕ, η * L ≤ k + 1 → M + k ≤ L → IsSupSampling C M (Z.pt L) := by
  obtain ⟨-, C, hC, hMZ⟩ := hZ
  by_cases hptop : p = ∞
  · refine ⟨C, fun L M k _ hMk f hf ↦ ?_⟩
    have := hMZ L f (polySpace_mono (by omega) hf)
    rwa [ite_eq_left hptop] at this
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp; simpa using this
  have hq0 : 0 < p.toReal := by linarith
  set q := p.toReal
  obtain ⟨N, hN, hNik⟩ := exists_norm_rpow_le hd hq0
  obtain ⟨I, hI, hint⟩ := exists_integral_peakPoly_le hd
  obtain ⟨c₀, D, _, hD, hdim⟩ := exists_dimPoly_bounds hd
  -- total constant
  set E := N * C * (C * D * (2 / η + 2) ^ d * I)
  have hE : 0 < E := by positivity
  refine ⟨E ^ q⁻¹, fun L M k hk hMk f hf ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_norm_eq f
  obtain ⟨J, hJm, hJ⟩ := exists_zonal_mem_polySpace u (natDegree_peakPoly_le d (k / 2))
  have hJk : J ∈ polySpace d k := polySpace_mono (by omega) hJm
  have hin (v : Sph d) : inner ℝ (v : EuclideanSpace ℝ (Fin (d + 1)))
      (u : EuclideanSpace ℝ (Fin (d + 1))) ∈ Icc (-1 : ℝ) 1 := by
    rw [← cos_geoDist]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hJn (v : Sph d) : ‖J v‖ = (peakPoly d (k / 2)).eval
      (inner ℝ (v : EuclideanSpace ℝ (Fin (d + 1))) (u : EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [hJ, Complex.norm_real, Real.norm_of_nonneg (eval_peakPoly_nonneg _ _ _)]
  have hJ1 (v : Sph d) : ‖J v‖ ≤ 1 := by rw [hJn]; exact eval_peakPoly_le_one hd _ (hin v)
  have hJu : J u = 1 := by
    rw [hJ, ← cos_geoDist, geoDist_self, Real.cos_zero, eval_one_peakPoly]; simp
  have hπ : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  -- left MZ inequality for J
  have hl := hMZ L J (polySpace_mono (by omega) hJk)
  have hr := hMZ L (f * J) (polySpace_mono (by omega) (mul_mem_polySpace hf hJk))
  rw [ite_eq_right hptop] at hl hr
  have hJint : ∫ v, ‖J v‖ ^ q ∂(surface d) ≤ I / (((k / 2 : ℕ) : ℝ) + 1) ^ d := by
    refine le_trans (integral_mono ?_ ?_ fun v ↦ ?_) (hint (k/2) u)
    · exact (Continuous.rpow_const (by fun_prop) fun _ ↦
        Or.inr hq0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have : Continuous fun v : Sph d ↦ ‖J v‖ := by fun_prop
      refine Integrable.congr (this.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall hJn)
    · dsimp only
      rw [← hJn]
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hJ1 v) zero_le_one hq
  have hk2 : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 1) := by
    have : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    exact_mod_cast this
  have hLk : (L : ℝ) + 1 ≤ (2 / η + 2) * (((k / 2 : ℕ) : ℝ) + 1) := by
    have h1 : (L:ℝ) ≤ (k + 1) / η := by rw [le_div_iff₀ hη]; linarith
    have h2 : ((k:ℝ) + 1) / η ≤ (2 * (((k / 2 : ℕ) : ℝ) + 1)) / η := by gcongr
    have h3 : (2 * (((k / 2 : ℕ) : ℝ) + 1)) / η = 2 / η * (((k / 2 : ℕ) : ℝ) + 1) := by ring
    have : (0:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsumJ : ∑ j, ‖J (Z.pt L j)‖ ^ q ≤ C * D * (2 / η + 2) ^ d * I := by
    have h1 := hl.1.trans hJint
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ, inv_mul_le_iff₀ hC] at h1
    refine h1.trans ?_
    have h2 : (dimPoly d L : ℝ) ≤ D * ((2 / η + 2) * (((k / 2 : ℕ) : ℝ) + 1)) ^ d :=
      ((hdim L).2).trans (by gcongr)
    calc C * (I / (((k / 2 : ℕ) : ℝ) + 1) ^ d * dimPoly d L)
        ≤ C * (I / (((k / 2 : ℕ) : ℝ) + 1) ^ d *
            (D * ((2 / η + 2) * (((k / 2 : ℕ) : ℝ) + 1)) ^ d)) := by gcongr
      _ = _ := by rw [mul_pow]; field_simp
  set S := ⨆ j, ‖f (Z.pt L j)‖
  have hS : ∀ j, ‖f (Z.pt L j)‖ ≤ S := le_ciSup (Set.finite_range _).bddAbove
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hfin : ‖f‖ ^ q ≤ E * S ^ q := by
    calc ‖f‖ ^ q = ‖(f * J) u‖ ^ q := by rw [mul_apply, hJu, mul_one, hu]
      _ ≤ ‖f * J‖ ^ q := Real.rpow_le_rpow (norm_nonneg _) ((f * J).norm_coe_le_norm u) hq0.le
      _ ≤ N * dimPoly d L * ∫ v, ‖(f * J) v‖ ^ q ∂(surface d) :=
          hNik L _ (polySpace_mono (by omega) (mul_mem_polySpace hf hJk))
      _ ≤ N * dimPoly d L * (C / dimPoly d L * ∑ j, ‖(f * J) (Z.pt L j)‖ ^ q) := by
          gcongr; exact hr.2
      _ = N * C * ∑ j, ‖(f * J) (Z.pt L j)‖ ^ q := by field_simp
      _ ≤ N * C * ∑ j, S ^ q * ‖J (Z.pt L j)‖ ^ q := by
          gcongr with j
          rw [mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          gcongr
          exact hS j
      _ = N * C * (S ^ q * ∑ j, ‖J (Z.pt L j)‖ ^ q) := by simp_rw [← Finset.mul_sum]
      _ ≤ N * C * (S ^ q * (C * D * (2 / η + 2) ^ d * I)) := by gcongr
      _ = E * S ^ q := by ring
  have := Real.rpow_le_rpow (by positivity) hfin (inv_nonneg.2 hq0.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hq0.ne', Real.mul_rpow hE.le (by positivity),
    Real.rpow_rpow_inv hS0 hq0.ne'] at this

/-- An `L^p`-interpolating array has Lagrange functions in `Π_L` that are uniformly bounded. -/
theorem IsInterpolating.exists_lagrange (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hZ : IsInterpolating p Z) : ∃ C : ℝ, ∀ L (j : Fin (Z.card L)),
      ∃ f ∈ polySpace d L, (∀ k, f (Z.pt L k) = if j = k then 1 else 0) ∧ ‖f‖ ≤ C := by
  classical
  -- it is enough to bound, for every choice `j(L)`, the best norm: argue by contradiction
  by_contra hcon
  push Not at hcon
  -- `a L j`: infimum of the sup norms
  let S (L : ℕ) (j : Fin (Z.card L)) : Set C(Sph d, ℂ) :=
    {f | f ∈ polySpace d L ∧ ∀ k, f (Z.pt L k) = if j = k then 1 else 0}
  let a (L : ℕ) (j : Fin (Z.card L)) : ℝ≥0∞ := ⨅ f ∈ S L j, ‖f‖ₑ
  have hworst (L : ℕ) : ∃ c : Fin (Z.card L) → ℂ, (∀ j, ‖c j‖ ≤ 1) ∧ (∑ j, ‖c j‖ ≤ 1) ∧
      ∀ j, ∃ j', (∀ k, c k = if j' = k then 1 else 0) ∧ a L j ≤ a L j' := by
    rcases isEmpty_or_nonempty (Fin (Z.card L)) with h | h
    · exact ⟨fun _ ↦ 0, by simp, by simp, fun j ↦ h.elim j⟩
    · obtain ⟨j', hj'⟩ := Finite.exists_max (a L)
      refine ⟨fun k ↦ if j' = k then 1 else 0, fun j ↦ ?_, ?_, fun j ↦ ⟨j', fun _ ↦ rfl, hj' j⟩⟩
      · dsimp only; split_ifs <;> simp
      · simp [apply_ite]
  choose c hc1 hcs hc using hworst
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ L, ∃ f ∈ polySpace d L, (∀ j, f (Z.pt L j) = c L j) ∧ ‖f‖ ≤ B := by
    by_cases hptop : p = ∞
    · obtain ⟨Q, hQ, ⟨B, hB⟩, hQc⟩ := hZ.2 c ⟨1, fun L ↦ by simpa [hptop] using hc1 L⟩
      exact ⟨B, fun L ↦ ⟨Q L, hQ L, hQc L, by simpa [hptop] using hB L⟩⟩
    · have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
      have hq0 : 0 < p.toReal := by linarith
      set q := p.toReal
      obtain ⟨N, hN, hNik⟩ := exists_norm_rpow_le hd hq0
      have hπ (L : ℕ) : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
      let t (L : ℕ) : ℝ := (dimPoly d L : ℝ) ^ q⁻¹
      have ht (L) : 0 < t L := Real.rpow_pos_of_pos (hπ L) _
      have htq (L) : t L ^ q = dimPoly d L := Real.rpow_inv_rpow (hπ L).le hq0.ne'
      obtain ⟨Q, hQ, ⟨B, hB⟩, hQc⟩ := hZ.2 (fun L j ↦ (t L : ℂ) * c L j) ⟨1, fun L ↦ by
        rw [ite_eq_right hptop]
        have h1 : ∑ j, ‖(t L : ℂ) * c L j‖ ^ q ≤ dimPoly d L * ∑ j, ‖c L j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.norm_real,
            Real.norm_of_nonneg (ht L).le, htq]
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hc1 L j) zero_le_one hq
        rw [one_div, inv_mul_le_iff₀ (hπ L)]
        exact h1.trans (by have := hcs L; have := hπ L; nlinarith)⟩
      refine ⟨(N * B) ^ q⁻¹, fun L ↦
        ⟨((t L)⁻¹ : ℂ) • Q L, Submodule.smul_mem _ _ (hQ L), fun j ↦ ?_, ?_⟩⟩
      · have : (t L : ℂ) ≠ 0 := by exact_mod_cast (ht L).ne'
        simp [hQc, this]
      · have h2 := hB L
        rw [ite_eq_right hptop] at h2
        have h3 := hNik L _ (hQ L)
        have : 0 ≤ B := le_trans (integral_nonneg fun _ ↦ by positivity) h2
        have h4 : ‖Q L‖ ^ q ≤ N * dimPoly d L * B := h3.trans (by gcongr)
        have h5 : ‖((t L)⁻¹ : ℂ) • Q L‖ ^ q ≤ N * B := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht L).le,
            Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (ht L).le, htq,
            inv_mul_le_iff₀ (hπ L)]
          linarith
        have h6 := Real.rpow_le_rpow (by positivity) h5 (inv_nonneg.2 hq0.le)
        rwa [Real.rpow_rpow_inv (norm_nonneg _) hq0.ne'] at h6
  obtain ⟨L, j, hj⟩ := hcon (max B 0 + 1)
  obtain ⟨j', hj'c, hj'⟩ := hc L j
  obtain ⟨f, hf, hfc, hfB⟩ := hB L
  have h1 : a L j' ≤ ENNReal.ofReal (max B 0) := by
    refine (iInf₂_le f ⟨hf, fun k ↦ (hfc k).trans (hj'c k)⟩).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hfB.trans (le_max_left _ _))
  have h2 : a L j < ENNReal.ofReal (max B 0 + 1) :=
    (hj'.trans h1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  simp only [a, iInf_lt_iff] at h2
  obtain ⟨g, hg, hgn⟩ := h2
  have h3 := hj g hg.1 hg.2
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hgn
  linarith

/-- An `L^p`-interpolating array is uniformly separated. -/
theorem IsInterpolating.uniformlySeparated (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hZ : IsInterpolating p Z) : UniformlySeparated Z := by
  obtain ⟨C, hC⟩ := hZ.exists_lagrange hd hp
  set K := max C 1
  have : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (18 * K), by positivity, fun L j k hjk ↦ ?_⟩
  obtain ⟨f, hf, hfk, hfn⟩ := hC L j
  have h := norm_sub_le_of_mem_polySpace hd hf (Z.pt L j) (Z.pt L k)
  rw [hfk, hfk, ite_eq_left rfl, ite_eq_right hjk, sub_zero, norm_one] at h
  have h1 := dist_le_geoDist (Z.pt L j) (Z.pt L k)
  have := geoDist_nonneg (Z.pt L j) (Z.pt L k)
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hfK : ‖f‖ ≤ K := hfn.trans (le_max_left _ _)
  calc 1 ≤ 18 * L * ‖f‖ * dist (Z.pt L j) (Z.pt L k) := h
    _ ≤ 18 * (L + 1) * K * geoDist (Z.pt L j) (Z.pt L k) := by gcongr; linarith
    _ = _ := by ring

/-- The points of the generation `L` of an `L^p`-interpolating array have localized Lagrange
functions of degree `L + k`. -/
theorem IsInterpolating.exists_hasLocalizedLagrange (hd : 1 ≤ d) {Z : TriangularArray d}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hZ : IsInterpolating p Z) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L k : ℕ, η * L ≤ k + 1 → HasLocalizedLagrange C m L (L + k) (Z.pt L) := by
  obtain ⟨B, hB⟩ := hZ.exists_lagrange hd hp
  obtain ⟨C, hC⟩ := exists_hasLocalizedLagrange_of_bounded hd m hη B
  choose f hf hfz hfB using hB
  exact ⟨C, fun L k hk ↦ hC L L k hk _ _ (f L) (hf L) (hfz L) (hfB L)⟩

/-- A set that controls the supremum norm of `Π_{L-[ηL]}` has at least `(1 - ε) π_L σ̃(B)` points in
every cap `B` of radius at least `A/L`. -/
theorem exists_le_count (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ C : ℝ, ∃ A : ℝ, 0 < A ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsSupSampling C (L - ⌊η * L⌋₊) z →
        ∀ (u : Sph d) (r : ℝ), A / L ≤ r →
          (1 - ε) * dimPoly d L * (normSurface d).real (cap u r) ≤
            Nat.card {j // z j ∈ cap u r} := by
  rcases le_or_gt 1 ε with h1 | h1
  · refine ⟨1 / 4, by norm_num, by norm_num, fun C ↦ ⟨1, one_pos, 0, fun L _ n z _ u r _ ↦ ?_⟩⟩
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Nat.cast_nonneg _)) measureReal_nonneg) (Nat.cast_nonneg _)
  -- the choice of `η`
  obtain ⟨η, hη, hη2, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ 1 - ε / 4 < (1 - 2 * η) ^ d := by
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 - 2 * η) ^ d) 0 := by fun_prop
    have hev := hcont.eventually (lt_mem_nhds (a := 1 - ε / 4) (by simpa using hε))
    have := (hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num))
    obtain ⟨η, h, h'⟩ := this.exists
    exact ⟨η, h'.1, h'.2, h⟩
  refine ⟨η, hη, hη2, fun C ↦ ?_⟩
  obtain ⟨m₀, hcard⟩ := exists_card_le hd
  obtain ⟨C₁, hloc⟩ := exists_hasLocalizedLagrange_of_isFekete hd m₀ hη
  obtain ⟨s, hs, hcmp⟩ := hcard C₁ C 1 one_pos
  obtain ⟨t, ht, _, hcap⟩ := exists_normSurface_cap_le_mul hd (η := ε / 4) (by positivity)
  have hlim : Tendsto (fun L : ℕ ↦ ((L - 2 * ⌊η * L⌋₊ : ℕ) : ℝ) / L) atTop (𝓝 (1 - 2 * η)) := by
    have h3 : Tendsto (fun L : ℕ ↦ (⌊η * (L : ℝ)⌋₊ : ℝ) / L) atTop (𝓝 η) :=
      (tendsto_nat_floor_mul_div_atTop hη.le).comp tendsto_natCast_atTop_atTop
    refine ((h3.const_mul 2).const_sub 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : (0:ℝ) < L := by exact_mod_cast hL
    have hf : 2 * ⌊η * (L:ℝ)⌋₊ ≤ L := by
      have := Nat.floor_le (show 0 ≤ η * (L:ℝ) by positivity)
      have : (2 * ⌊η * (L:ℝ)⌋₊ : ℝ) ≤ L := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hf]; push_cast; field_simp
  have hdim := tendsto_dimPoly_div hd (by linarith : 0 < 1 - 2 * η) hlim
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hdim.eventually (lt_mem_nhds hηd))
  refine ⟨s / t, by positivity, max L₁ 1, fun L hL n z hz u r hr ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL1
  have hrat := hL₁ L ((le_max_left _ _).trans hL)
  have hπ : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  set k := ⌊η * (L:ℝ)⌋₊ with hk
  set N := L - 2 * k
  have hf : 2 * k ≤ L := by
    have := Nat.floor_le (show 0 ≤ η * (L:ℝ) by positivity)
    have : (2 * k : ℝ) ≤ L := by rw [hk]; nlinarith
    exact_mod_cast this
  obtain ⟨w, hw⟩ := exists_isFekete d N
  obtain ⟨T, hT⟩ := exists_le_card_mem_cap w u (r - s / L)
  have hw' := hw.comp_sphMap T
  have hsep : IsSepAt 1 L fun j ↦ sphMap T (w j) := fun i j hij ↦ by
    refine le_trans ?_ (hw'.isSepAt hd i j hij)
    have : (N:ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
    gcongr
  have hl := hloc L N k (Nat.lt_floor_add_one _).le _ _ hw'
  rw [show N + k = L - k by omega] at hl
  have hc := hcmp L (L - k) hL1 _ _ _ z hsep hl hz u (r - s / L)
  rw [sub_add_cancel] at hc
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hsr : s / L ≤ t * r := by
    rw [div_div, div_le_iff₀ (by positivity)] at hr
    rw [div_le_iff₀ hL']; linarith
  have hm := hcap u r (r - s / L) hr0 (by linarith)
  have hc' : (Nat.card {j // sphMap T (w j) ∈ cap u (r - s / L)} : ℝ) ≤
      Nat.card {j // z j ∈ cap u r} := by
    exact_mod_cast hc
  refine le_trans ?_ (hT.trans hc')
  rw [lt_div_iff₀ hπ] at hrat
  set σ := (normSurface d).real (cap u r)
  set σ' := (normSurface d).real (cap u (r - s / L))
  have : 0 ≤ σ' := measureReal_nonneg
  calc (1 - ε) * dimPoly d L * σ ≤ (1 - ε) * dimPoly d L * ((1 + ε / 4) * σ') := by
        gcongr
    _ = ((1 - ε) * (1 + ε / 4)) * (dimPoly d L * σ') := by ring
    _ ≤ (1 - ε / 4) * (dimPoly d L * σ') := by gcongr; nlinarith
    _ = ((1 - ε / 4) * dimPoly d L) * σ' := by ring
    _ ≤ _ := by gcongr

/-- A separated set with localized Lagrange functions in `Π_{L+[ηL]}` has at most
`(1 + ε) π_L σ̃(B)` points in every cap `B` of radius at least `A/L`. -/
theorem exists_count_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ C δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∃ L₀ : ℕ, ∀ L : ℕ,
      L₀ ≤ L → ∀ (n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z →
        HasLocalizedLagrange C m₀ L (L + ⌊η * L⌋₊) z → ∀ (u : Sph d) (r : ℝ), A / L ≤ r →
          (Nat.card {j // z j ∈ cap u r} : ℝ) ≤
            (1 + ε) * dimPoly d L * (normSurface d).real (cap u r) := by
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε := min_le_left _ _
  obtain ⟨η, hη, hη2, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1 + 2 * η) ^ d < 1 + e / 4 := by
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 + 2 * η) ^ d) 0 := by fun_prop
    have hev := hcont.eventually_lt_const (u := 1 + e / 4) (by norm_num; exact he)
    have := (hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
    obtain ⟨η, h, h'⟩ := this.exists
    exact ⟨η, h'.1, h'.2, h⟩
  obtain ⟨m₀, hcard⟩ := exists_card_le hd
  obtain ⟨C₂, hsup⟩ := exists_isSupSampling_of_isFekete hd (1 / η + 2)
  refine ⟨m₀, η, hη, hη2, fun C δ hδ ↦ ?_⟩
  obtain ⟨s, hs, hcmp⟩ := hcard C C₂ δ hδ
  obtain ⟨t, ht, _, hcap⟩ := exists_normSurface_cap_le_mul hd (η := e / 4) (by positivity)
  have hlim : Tendsto (fun L : ℕ ↦ ((L + 2 * ⌊η * L⌋₊ : ℕ) : ℝ) / L) atTop (𝓝 (1 + 2 * η)) := by
    have h3 : Tendsto (fun L : ℕ ↦ (⌊η * (L : ℝ)⌋₊ : ℝ) / L) atTop (𝓝 η) :=
      (tendsto_nat_floor_mul_div_atTop hη.le).comp tendsto_natCast_atTop_atTop
    refine ((h3.const_mul 2).const_add 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : (0:ℝ) < L := by exact_mod_cast hL
    push_cast; field_simp
  have hdim := tendsto_dimPoly_div hd (by linarith : 0 < 1 + 2 * η) hlim
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hdim.eventually (gt_mem_nhds hηd))
  refine ⟨s / t, by positivity, max L₁ 1, fun L hL n z hsep hz u r hr ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL1
  have hrat := hL₁ L ((le_max_left _ _).trans hL)
  have hπ : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  set k := ⌊η * (L:ℝ)⌋₊ with hk
  have hkl : η * L < k + 1 := Nat.lt_floor_add_one _
  obtain ⟨w, hw⟩ := exists_isFekete d (L + 2 * k)
  obtain ⟨T, hT⟩ := exists_card_mem_cap_le w u (r + s / L)
  have hK : ((L + 2 * k : ℕ) : ℝ) ≤ (1 / η + 2) * (k + 1) := by
    have h1 : (L:ℝ) ≤ (k + 1) / η := by rw [le_div_iff₀ hη]; linarith
    push_cast
    have : (1 / η + 2) * ((k:ℝ) + 1) = (k + 1) / η + 2 * k + 2 := by ring
    linarith
  have hs2 := hsup (L + 2 * k) k (L + k) hK (by omega) _ _ (hw.comp_sphMap T)
  have hc := hcmp L (L + k) hL1 _ _ z _ hsep hz hs2 u r
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hsL : 0 < s / L := by positivity
  have hsr : s / L ≤ t * r := by
    rw [div_div, div_le_iff₀ (by positivity)] at hr
    rw [div_le_iff₀ hL']; linarith
  have hm := hcap u (r + s / L) r (by positivity) (by nlinarith)
  rw [div_lt_iff₀ hπ] at hrat
  set σ := (normSurface d).real (cap u r)
  have : 0 ≤ σ := measureReal_nonneg
  calc (Nat.card {j // z j ∈ cap u r} : ℝ) ≤ _ := by exact_mod_cast hc
    _ ≤ _ := hT
    _ ≤ ((1 + e / 4) * dimPoly d L) * ((1 + e / 4) * σ) := by gcongr
    _ = ((1 + e / 4) * (1 + e / 4)) * (dimPoly d L * σ) := by ring
    _ ≤ (1 + ε) * (dimPoly d L * σ) := by gcongr; nlinarith
    _ = _ := by ring

end FeketeSphere
