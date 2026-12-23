/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Comparison

/-!
# Densities (M10)

Theorem 3.2 (J. Marzo), the densities of the arrays of Fekete points and of their perturbations, and
Corollary 3.4.

## Implementation notes

* The changes of degrees (M10.3 and M10.4) follow from two private lemmas, `lower_transfer` and
  `upper_transfer`, which compare the numbers of points at two sequences of degrees.
* NOTEBOOK: the sequence `[(1+ε)L]` used in the paper skips integers; `density_eq_one` uses also
  `[(1+ε)L] + 1`.
* NOTEBOOK: the density of `𝒵([(1+ε)L])` is `(1+ε)^d`, not `1+ε`; in Corollary 3.4 the
  perturbation parameter is chosen accordingly.
* SIMPLIFICATION: `density_eq_one` also follows from `exists_count_bounds`, whose proof does not
  use Theorems 2.1, 2.3 and 3.2.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FeketeSphere

variable {d : ℕ}

/-- `b ≤` the quotient of Definition 3.1, as an inequality for the number of points. -/
private theorem ofReal_le_densityQuotient_iff (Z : TriangularArray d) {α b : ℝ} {L : ℕ}
    (hα : 0 < α) (hL : 1 ≤ L) (z : Sph d) :
    ENNReal.ofReal b ≤ densityQuotient Z α L z ↔
      b * dimPoly d L * (normSurface d).real (cap z (α / L)) ≤ Z.count L z (α / L) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hs := normSurface_cap_pos z (div_pos hα hL')
  have hπ : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  have e : densityQuotient Z α L z =
      ENNReal.ofReal
        ((Z.count L z (α / L) : ℝ) / dimPoly d L / (normSurface d).real (cap z (α / L))) := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_div_of_pos hπ, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ofReal_measureReal]
    rfl
  rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hs, le_div_iff₀ hπ]
  constructor <;> intro h <;>
    linarith [mul_right_comm b ((normSurface d).real (cap z (α / L))) (dimPoly d L : ℝ)]

/-- The quotient of Definition 3.1 `≤ b`, as an inequality for the number of points. -/
private theorem densityQuotient_le_ofReal_iff (Z : TriangularArray d) {α b : ℝ} (hb : 0 ≤ b)
    {L : ℕ} (hα : 0 < α) (hL : 1 ≤ L)
    (z : Sph d) : densityQuotient Z α L z ≤ ENNReal.ofReal b ↔
      (Z.count L z (α / L) : ℝ) ≤ b * dimPoly d L * (normSurface d).real (cap z (α / L)) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hs := normSurface_cap_pos z (div_pos hα hL')
  have hπ : (0:ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  have e : densityQuotient Z α L z =
      ENNReal.ofReal
        ((Z.count L z (α / L) : ℝ) / dimPoly d L / (normSurface d).real (cap z (α / L))) := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_div_of_pos hπ, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ofReal_measureReal]
    rfl
  rw [e, ENNReal.ofReal_le_ofReal_iff hb, div_le_iff₀ hs, div_le_iff₀ hπ, mul_right_comm]

/-- Meaning of `D⁻(𝒵) ≥ a`. -/
theorem le_lowerDensity_iff (Z : TriangularArray d) {a : ℝ} :
    ENNReal.ofReal a ≤ lowerDensity Z ↔ ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
        (a - ε) * dimPoly d L * (normSurface d).real (cap z (α / L)) ≤ Z.count L z (α / L) := by
  constructor
  · intro h ε hε
    rcases le_or_gt a ε with hae | hae
    · refine ⟨0, fun α _ ↦ Eventually.of_forall fun L z ↦ le_trans ?_ (Nat.cast_nonneg _)⟩
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) measureReal_nonneg
    · have h1 : ENNReal.ofReal (a - ε) < lowerDensity Z :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)) h
      obtain ⟨α₀, hα₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf h1)
      refine ⟨max α₀ 1, fun α hα ↦ ?_⟩
      filter_upwards [eventually_lt_of_lt_liminf (hα₀ α (le_trans (le_max_left _ _) hα)),
        eventually_ge_atTop 1] with L hL hL1 z
      exact (ofReal_le_densityQuotient_iff Z
        (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hα)) hL1 z).1
        (hL.le.trans (iInf_le _ z))
  · intro h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have h2 : ENNReal.ofReal (a - ε) ≤ lowerDensity Z := by
      obtain ⟨α₀, hα₀⟩ := h ε (by exact_mod_cast hε)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop (max α₀ 1)] with α hα
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hα₀ α ((le_max_left _ _).trans hα), eventually_ge_atTop 1] with L hL hL1
      exact le_iInf fun z ↦ (ofReal_le_densityQuotient_iff Z (lt_of_lt_of_le one_pos
        ((le_max_right _ _).trans hα)) hL1 z).2 (hL z)
    calc ENNReal.ofReal a ≤ ENNReal.ofReal (a - ε) + ENNReal.ofReal ε := by
          simpa using ENNReal.ofReal_add_le (p := a - ε) (q := ε)
      _ ≤ _ := by gcongr; simp

/-- Meaning of `D⁺(𝒵) ≤ a`. -/
theorem upperDensity_le_iff (Z : TriangularArray d) {a : ℝ} (ha : 0 ≤ a) :
    upperDensity Z ≤ ENNReal.ofReal a ↔ ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
        (Z.count L z (α / L) : ℝ) ≤
          (a + ε) * dimPoly d L * (normSurface d).real (cap z (α / L)) := by
  constructor
  · intro h ε hε
    have h1 : upperDensity Z < ENNReal.ofReal (a + ε) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨α₀, hα₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt h1)
    refine ⟨max α₀ 1, fun α hα ↦ ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt (hα₀ α (le_trans (le_max_left _ _) hα)),
      eventually_ge_atTop 1] with L hL hL1 z
    exact (densityQuotient_le_ofReal_iff Z (by linarith)
      (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hα)) hL1 z).1
      ((le_iSup _ z).trans hL.le)
  · intro h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0:ℝ) < ε := by exact_mod_cast hε
    obtain ⟨α₀, hα₀⟩ := h ε hε'
    have h2 : upperDensity Z ≤ ENNReal.ofReal (a + ε) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop (max α₀ 1)] with α hα
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hα₀ α ((le_max_left _ _).trans hα), eventually_ge_atTop 1] with L hL hL1
      exact iSup_le fun z ↦ (densityQuotient_le_ofReal_iff Z (by linarith) (lt_of_lt_of_le one_pos
        ((le_max_right _ _).trans hα)) hL1 z).2 (hL z)
    refine h2.trans (ENNReal.ofReal_add_le.trans (by gcongr; simp))

theorem lowerDensity_le_upperDensity (Z : TriangularArray d) :
    lowerDensity Z ≤ upperDensity Z := by
  have := nonempty_sph d
  refine le_trans (liminf_le_liminf (Eventually.of_forall fun α ↦ ?_)) liminf_le_limsup
  exact (liminf_le_liminf (Eventually.of_forall fun L ↦ iInf_le_iSup)).trans liminf_le_limsup

/-- **Theorem 3.2** (J. Marzo), first part: `D⁻(𝒵) ≥ 1` for an `L^p`-MZ array. The paper
assumes that the array is uniformly separated; this is not necessary. -/
theorem theorem3_2_mz (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsMZ p Z) : 1 ≤ lowerDensity Z := by
  rw [← ENNReal.ofReal_one, le_lowerDensity_iff]
  intro ε hε
  obtain ⟨η, hη, hη2, hc⟩ := exists_le_count hd hε
  obtain ⟨C, hC⟩ := hZ.exists_isSupSampling hd hp hη
  obtain ⟨A, -, L₀, h⟩ := hc C
  refine ⟨A, fun α hα ↦ ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL z
  have hk : ⌊η * L⌋₊ ≤ L := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith)
  exact h L hL _ _ (hC L (L - ⌊η * L⌋₊) ⌊η * L⌋₊ (Nat.lt_floor_add_one _).le (by omega)) z
    (α / L) (by gcongr)

/-- **Theorem 3.2** (J. Marzo), second part: `D⁺(𝒵) ≤ 1` for an `L^p`-interpolating
array. The paper assumes that the array is uniformly separated; this is always true
(`IsInterpolating.uniformlySeparated`). -/
theorem theorem3_2_interpolating (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsInterpolating p Z) : upperDensity Z ≤ 1 := by
  rw [← ENNReal.ofReal_one, upperDensity_le_iff Z zero_le_one]
  intro ε hε
  obtain ⟨m₀, η, hη, -, h⟩ := exists_count_le hd hε
  obtain ⟨δ, hδ, hsep⟩ := hZ.uniformlySeparated hd hp
  obtain ⟨C, hC⟩ := hZ.exists_hasLocalizedLagrange hd hp m₀ hη
  obtain ⟨A, -, L₀, h'⟩ := h C δ hδ
  refine ⟨A, fun α hα ↦ ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL z
  exact h' L hL _ _ (hsep L) (hC L _ (Nat.lt_floor_add_one _).le) z (α / L) (by gcongr)

/-- The number of points in a cap is monotone in the radius. -/
private theorem count_mono (Z : TriangularArray d) (N : ℕ) (z : Sph d) {r r' : ℝ} (h : r ≤ r') :
    Z.count N z r ≤ Z.count N z r' :=
  Nat.card_le_card_of_injective (fun j ↦ ⟨j.val, lt_of_lt_of_le j.property h⟩)
    fun _ _ hj ↦ Subtype.ext (Subtype.mk.inj hj)

/-- The number of points of the generation `L` of `𝒵 ∘ m`. -/
private theorem count_comp (Z : TriangularArray d) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (L : ℕ) (z : Sph d) (r : ℝ) : (Z.comp m hm).count L z r = Z.count (m L) z r := rfl

/-- Transfer of a lower bound for the number of points of the generations `G L` from the degrees
`A L` to the degrees `B L`, if `A L / B L → s` and `π_{A L} / π_{B L} → D`. -/
private theorem lower_transfer (hd : 1 ≤ d) (Z : TriangularArray d) {a s D : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hD : 0 < D) {G A B : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hAB : Tendsto (fun L ↦ (A L : ℝ) / B L) atTop (𝓝 s))
    (hdim : Tendsto (fun L ↦ (dimPoly d (A L) : ℝ) / dimPoly d (B L)) atTop (𝓝 D))
    (h : ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (a - ε) * dimPoly d (A L) * (normSurface d).real (cap z (α / A L)) ≤
        Z.count (G L) z (α / A L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (a * D - ε) * dimPoly d (B L) * (normSurface d).real (cap z (α / B L)) ≤
        Z.count (G L) z (α / B L) := by
  obtain ⟨ε₁, hε₁, hε₁a, hc⟩ : ∃ x : ℝ, 0 < x ∧ x < min a D ∧
      a * D - ε < (a - x) * (D - x) * (1 + x)⁻¹ := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (a - x) * (D - x) * (1 + x)⁻¹) 0 := by
      have : ContinuousAt (fun x : ℝ ↦ (1 + x)⁻¹) 0 :=
        ContinuousAt.inv₀ (f := fun x : ℝ ↦ 1 + x) (by fun_prop) (by norm_num)
      fun_prop
    have hev := hcont.eventually (lt_mem_nhds (a := a * D - ε) (by simpa using hε))
    obtain ⟨x, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (lt_min ha hD))).exists
    exact ⟨x, h2.1, h2.2, h1⟩
  have haε : 0 ≤ a - ε₁ := by linarith [min_le_left a D]
  have : 0 ≤ D - ε₁ := by linarith [min_le_right a D]
  obtain ⟨τ, hτ, hτ1, hcap⟩ := exists_normSurface_cap_le_mul hd hε₁
  obtain ⟨α₀, hα₀⟩ := h ε₁ hε₁
  have hfac : 0 < s * (1 - τ / 2) := mul_pos hs (by linarith)
  refine ⟨max (α₀ / (s * (1 - τ / 2))) 1, fun α hα ↦ ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hα)
  set β := α * (s * (1 - τ / 2)) with hβ
  have hβ₀ : α₀ ≤ β := by
    have := (le_max_left _ _).trans hα
    rwa [div_le_iff₀ hfac] at this
  have hr : Tendsto (fun L ↦ s * (1 - τ / 2) / ((A L : ℝ) / B L)) atTop (𝓝 (1 - τ / 2)) := by
    have := (tendsto_const_nhds (x := s * (1 - τ / 2))).div hAB hs.ne'
    rwa [mul_div_cancel_left₀ _ hs.ne'] at this
  filter_upwards [hα₀ β hβ₀, hr.eventually (Ioo_mem_nhds (show 1 - τ < 1 - τ / 2 by linarith)
      (show 1 - τ / 2 < 1 by linarith)),
    hdim.eventually (lt_mem_nhds (show D - ε₁ < D by linarith)), hA.eventually_ge_atTop 1,
    hB.eventually_ge_atTop 1] with L h1 h2 h3 h4 h5 z
  have hAL : (0 : ℝ) < A L := by exact_mod_cast h4
  have hBL : (0 : ℝ) < B L := by exact_mod_cast h5
  have hπB : (0 : ℝ) < dimPoly d (B L) := by exact_mod_cast dimPoly_pos d _
  have e1 : β / A L = s * (1 - τ / 2) / ((A L : ℝ) / B L) * (α / B L) := by
    rw [hβ]; field_simp
  have hαB : 0 < α / B L := by positivity
  have g1 : (1 - τ) * (α / B L) ≤ β / A L := by rw [e1]; gcongr; exact h2.1.le
  have g2 : β / A L ≤ α / B L := by rw [e1]; exact mul_le_of_le_one_left hαB.le h2.2.le
  have g3 := hcap z _ _ hαB g1
  have g4 := count_mono Z (G L) z g2
  have g5 := h1 z
  rw [lt_div_iff₀ hπB] at h3
  set σ := (normSurface d).real (cap z (α / B L))
  set σ' := (normSurface d).real (cap z (β / A L))
  have : 0 ≤ σ := measureReal_nonneg
  have g6 : (1 + ε₁)⁻¹ * σ ≤ σ' := by rwa [inv_mul_le_iff₀ (by positivity)]
  calc (a * D - ε) * dimPoly d (B L) * σ
      ≤ ((a - ε₁) * (D - ε₁) * (1 + ε₁)⁻¹) * dimPoly d (B L) * σ := by gcongr
    _ = (a - ε₁) * ((D - ε₁) * dimPoly d (B L)) * ((1 + ε₁)⁻¹ * σ) := by ring
    _ ≤ (a - ε₁) * dimPoly d (A L) * σ' := by gcongr
    _ ≤ _ := g5.trans (by exact_mod_cast g4)

/-- Transfer of an upper bound for the number of points of the generations `G L` from the degrees
`A L` to the degrees `B L`, if `A L / B L → s` and `π_{A L} / π_{B L} → D`. -/
private theorem upper_transfer (hd : 1 ≤ d) (Z : TriangularArray d) {a s D : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s) (hD : 0 < D) {G A B : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hAB : Tendsto (fun L ↦ (A L : ℝ) / B L) atTop (𝓝 s))
    (hdim : Tendsto (fun L ↦ (dimPoly d (A L) : ℝ) / dimPoly d (B L)) atTop (𝓝 D))
    (h : ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (Z.count (G L) z (α / A L) : ℝ) ≤
        (a + ε) * dimPoly d (A L) * (normSurface d).real (cap z (α / A L)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (Z.count (G L) z (α / B L) : ℝ) ≤
        (a * D + ε) * dimPoly d (B L) * (normSurface d).real (cap z (α / B L)) := by
  obtain ⟨ε₁, hε₁, hc⟩ : ∃ x : ℝ, 0 < x ∧ (a + x) * (D + x) * (1 + x) < a * D + ε := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (a + x) * (D + x) * (1 + x)) 0 := by fun_prop
    have hev := hcont.eventually_lt_const (u := a * D + ε) (by simpa using hε)
    obtain ⟨x, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨x, h2, h1⟩
  obtain ⟨τ, hτ, hτ1, hcap⟩ := exists_normSurface_cap_le_mul hd hε₁
  obtain ⟨α₀, hα₀⟩ := h ε₁ hε₁
  have hfac : 0 < s * (1 + τ / 4) := mul_pos hs (by linarith)
  refine ⟨max (α₀ / (s * (1 + τ / 4))) 1, fun α hα ↦ ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hα)
  set β := α * (s * (1 + τ / 4)) with hβ
  have hβ₀ : α₀ ≤ β := by
    have := (le_max_left _ _).trans hα
    rwa [div_le_iff₀ hfac] at this
  have hr : Tendsto (fun L ↦ s * (1 + τ / 4) / ((A L : ℝ) / B L)) atTop (𝓝 (1 + τ / 4)) := by
    have := (tendsto_const_nhds (x := s * (1 + τ / 4))).div hAB hs.ne'
    rwa [mul_div_cancel_left₀ _ hs.ne'] at this
  filter_upwards [hα₀ β hβ₀, hr.eventually (Ioo_mem_nhds (show 1 < 1 + τ / 4 by linarith)
      (show 1 + τ / 4 < 1 + τ / 2 by linarith)),
    hdim.eventually (gt_mem_nhds (show D < D + ε₁ by linarith)), hA.eventually_ge_atTop 1,
    hB.eventually_ge_atTop 1] with L h1 h2 h3 h4 h5 z
  have hAL : (0 : ℝ) < A L := by exact_mod_cast h4
  have hBL : (0 : ℝ) < B L := by exact_mod_cast h5
  have hπB : (0 : ℝ) < dimPoly d (B L) := by exact_mod_cast dimPoly_pos d _
  have e1 : β / A L = s * (1 + τ / 4) / ((A L : ℝ) / B L) * (α / B L) := by
    rw [hβ]; field_simp
  have hαB : 0 < α / B L := by positivity
  have hβA : 0 < β / A L := div_pos (mul_pos hαpos hfac) hAL
  have g1 : α / B L ≤ β / A L := by rw [e1]; exact le_mul_of_one_le_left hαB.le h2.1.le
  have g2 : (1 - τ) * (β / A L) ≤ α / B L := by
    rw [e1, ← mul_assoc]
    refine mul_le_of_le_one_left hαB.le ?_
    have : (1 - τ) * (s * (1 + τ / 4) / ((A L : ℝ) / B L)) ≤ (1 - τ) * (1 + τ / 2) :=
      mul_le_mul_of_nonneg_left h2.2.le (by linarith)
    nlinarith
  have g3 := hcap z _ _ hβA g2
  have g4 := count_mono Z (G L) z g1
  have g5 := h1 z
  rw [div_lt_iff₀ hπB] at h3
  set σ := (normSurface d).real (cap z (α / B L))
  set σ' := (normSurface d).real (cap z (β / A L))
  have : 0 ≤ σ' := measureReal_nonneg
  have : 0 ≤ a + ε₁ := by linarith
  calc (Z.count (G L) z (α / B L) : ℝ) ≤ Z.count (G L) z (β / A L) := by exact_mod_cast g4
    _ ≤ (a + ε₁) * dimPoly d (A L) * σ' := g5
    _ ≤ (a + ε₁) * ((D + ε₁) * dimPoly d (B L)) * ((1 + ε₁) * σ) := by gcongr
    _ = ((a + ε₁) * (D + ε₁) * (1 + ε₁)) * dimPoly d (B L) * σ := by ring
    _ ≤ _ := by gcongr

/-- A property of all the degrees `m i L`, `L` large, holds for all large degrees, if the `m i`
cover all large integers. -/
private theorem eventually_of_cover {ι : Type*} [Finite ι] {m : ι → ℕ → ℕ}
    (hcov : ∀ᶠ N : ℕ in atTop, ∃ i L, m i L = N) {P : ℕ → Prop}
    (h : ∀ i, ∀ᶠ L : ℕ in atTop, P (m i L)) : ∀ᶠ N : ℕ in atTop, P N := by
  choose L₁ hL₁ using fun i ↦ eventually_atTop.1 (h i)
  have : (⋃ i, (m i) '' Set.Iio (L₁ i)).Finite :=
    Set.finite_iUnion fun i ↦ (Set.finite_Iio _).image _
  obtain ⟨B, hB⟩ := this.bddAbove
  filter_upwards [hcov, eventually_gt_atTop B] with N ⟨i, L, hiL⟩ hN
  subst hiL
  refine hL₁ i L (le_of_not_gt fun hL ↦ ?_)
  exact absurd (hB (mem_iUnion.2 ⟨i, L, hL, rfl⟩)) (not_le.2 hN)

/-- The inverse of the hypothesis `m(L)/L → t`. -/
private theorem tendsto_div_of_tendsto_div {m : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) / m L) atTop (𝓝 (1 / t)) := by
  simpa [inv_div, one_div] using hmt.inv₀ ht.ne'

/-- `π_L / π_{m(L)} → t^{-d}` if `m(L)/L → t`. -/
private theorem tendsto_dimPoly_div_inv (hd : 1 ≤ d) {m : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ) / dimPoly d (m L)) atTop (𝓝 (1 / t ^ d)) := by
  simpa [inv_div, one_div] using (tendsto_dimPoly_div hd ht hmt).inv₀ (pow_ne_zero d ht.ne')

/-- Change of the degrees, lower density: if `m(L)/L → t`, then `D⁻(𝒵 ∘ m) ≥ t^d D⁻(𝒵)`. -/
theorem le_lowerDensity_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ht : 0 < t)
    (h : ENNReal.ofReal a ≤ lowerDensity Z) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    ENNReal.ofReal (t ^ d * a) ≤ lowerDensity (Z.comp m hm) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.le d) ha)]
    exact zero_le
  rw [le_lowerDensity_iff]
  intro ε hε
  obtain ⟨α₀, hα₀⟩ := lower_transfer hd Z ha ht (pow_pos ht d) (G := m) (A := m) (B := fun L ↦ L) hm
    tendsto_id hmt (tendsto_dimPoly_div hd ht hmt) (fun ε₁ hε₁ ↦ by
      obtain ⟨α₀, hα₀⟩ := (le_lowerDensity_iff Z).1 h ε₁ hε₁
      exact ⟨α₀, fun α hα ↦ hm.eventually (hα₀ α hα)⟩) hε
  refine ⟨α₀, fun α hα ↦ (hα₀ α hα).mono fun L hL z ↦ ?_⟩
  rw [mul_comm (t ^ d)]
  exact hL z

/-- Change of the degrees, upper density: if `m(L)/L → t`, then `D⁺(𝒵 ∘ m) ≤ t^d D⁺(𝒵)`. -/
theorem upperDensity_comp_le (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 < t) (h : upperDensity Z ≤ ENNReal.ofReal a) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    upperDensity (Z.comp m hm) ≤ ENNReal.ofReal (t ^ d * a) := by
  rw [upperDensity_le_iff _ (mul_nonneg (pow_nonneg ht.le d) ha)]
  intro ε hε
  obtain ⟨α₀, hα₀⟩ := upper_transfer hd Z ha ht (pow_pos ht d) (G := m) (A := m) (B := fun L ↦ L) hm
    tendsto_id hmt (tendsto_dimPoly_div hd ht hmt) (fun ε₁ hε₁ ↦ by
      obtain ⟨α₀, hα₀⟩ := (upperDensity_le_iff Z ha).1 h ε₁ hε₁
      exact ⟨α₀, fun α hα ↦ hm.eventually (hα₀ α hα)⟩) hε
  refine ⟨α₀, fun α hα ↦ (hα₀ α hα).mono fun L hL z ↦ ?_⟩
  rw [mul_comm (t ^ d)]
  exact hL z

/-- The density of `𝒵` from those of finitely many arrays `𝒵 ∘ m_i` whose degrees cover all large
integers. -/
theorem le_lowerDensity_of_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ}
    (ht : 0 < t) {ι : Type*} [Finite ι] {m : ι → ℕ → ℕ} (hm : ∀ i, Tendsto (m i) atTop atTop)
    (hmt : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 t))
    (hcov : ∀ᶠ N : ℕ in atTop, ∃ i L, m i L = N)
    (h : ∀ i, ENNReal.ofReal a ≤ lowerDensity (Z.comp (m i) (hm i))) :
    ENNReal.ofReal (a / t ^ d) ≤ lowerDensity Z := by
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha (pow_nonneg ht.le d))]
    exact zero_le
  rw [le_lowerDensity_iff]
  intro ε hε
  rw [← mul_one_div]
  have key (i : ι) := lower_transfer hd Z ha (one_div_pos.2 ht) (one_div_pos.2 (pow_pos ht d))
    (G := m i) (A := fun L ↦ L) (B := m i) tendsto_id (hm i)
    (tendsto_div_of_tendsto_div ht (hmt i)) (tendsto_dimPoly_div_inv hd ht (hmt i))
    (fun ε₁ hε₁ ↦ by simpa only [count_comp] using (le_lowerDensity_iff _).1 (h i) ε₁ hε₁) hε
  choose α₀ hα₀ using key
  obtain ⟨α₁, hα₁⟩ := (Set.finite_range α₀).bddAbove
  exact ⟨α₁, fun α hα ↦ eventually_of_cover hcov fun i ↦ hα₀ i α ((hα₁ ⟨i, rfl⟩).trans hα)⟩

/-- The upper density of `𝒵` from those of finitely many arrays `𝒵 ∘ m_i` whose degrees cover all
large integers. -/
theorem upperDensity_le_of_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 < t) {ι : Type*} [Finite ι] {m : ι → ℕ → ℕ} (hm : ∀ i, Tendsto (m i) atTop atTop)
    (hmt : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 t))
    (hcov : ∀ᶠ N : ℕ in atTop, ∃ i L, m i L = N)
    (h : ∀ i, upperDensity (Z.comp (m i) (hm i)) ≤ ENNReal.ofReal a) :
    upperDensity Z ≤ ENNReal.ofReal (a / t ^ d) := by
  rw [upperDensity_le_iff _ (div_nonneg ha (pow_nonneg ht.le d))]
  intro ε hε
  rw [← mul_one_div]
  have key (i : ι) := upper_transfer hd Z ha (one_div_pos.2 ht) (one_div_pos.2 (pow_pos ht d))
    (G := m i) (A := fun L ↦ L) (B := m i) tendsto_id (hm i)
    (tendsto_div_of_tendsto_div ht (hmt i)) (tendsto_dimPoly_div_inv hd ht (hmt i))
    (fun ε₁ hε₁ ↦ by simpa only [count_comp] using (upperDensity_le_iff _ ha).1 (h i) ε₁ hε₁) hε
  choose α₀ hα₀ using key
  obtain ⟨α₁, hα₁⟩ := (Set.finite_range α₀).bddAbove
  exact ⟨α₁, fun α hα ↦ eventually_of_cover hcov fun i ↦ hα₀ i α ((hα₁ ⟨i, rfl⟩).trans hα)⟩

/-- `[(1+ε)L]` and `[(1+ε)L] + 1` cover all the integers. -/
private theorem exists_floor_add_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (N : ℕ) :
    ∃ L : ℕ, ⌊(1 + ε) * (L : ℝ)⌋₊ = N ∨ ⌊(1 + ε) * (L : ℝ)⌋₊ + 1 = N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨L, h | h⟩ := ih
    · exact ⟨L, Or.inr (by rw [h])⟩
    · have a1 : ⌊(1 + ε) * (L : ℝ)⌋₊ + 1 ≤ ⌊(1 + ε) * ((L + 1 : ℕ) : ℝ)⌋₊ := by
        rw [← Nat.floor_add_one (by positivity)]
        exact Nat.floor_le_floor (by push_cast; nlinarith)
      have a2 : ⌊(1 + ε) * ((L + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊(1 + ε) * (L : ℝ)⌋₊ + 2 := by
        rw [← Nat.floor_add_ofNat (by positivity)]
        exact Nat.floor_le_floor (by push_cast; nlinarith)
      rcases Nat.lt_or_ge ⌊(1 + ε) * ((L + 1 : ℕ) : ℝ)⌋₊ (N + 1) with h3 | h3
      · exact ⟨L + 1, Or.inr (by omega)⟩
      · exact ⟨L + 1, Or.inl (by omega)⟩

/-- `[(1-ε)L]` takes all the integer values. -/
private theorem exists_floor_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (N : ℕ) :
    ∃ L : ℕ, ⌊(1 - ε) * (L : ℝ)⌋₊ = N := by
  have ht : 0 < 1 - ε := by linarith
  classical
  have hex : ∃ L : ℕ, N ≤ ⌊(1 - ε) * (L : ℝ)⌋₊ := by
    obtain ⟨L, hL⟩ := exists_nat_ge ((N : ℝ) / (1 - ε))
    exact ⟨L, Nat.le_floor (by rwa [div_le_iff₀' ht] at hL)⟩
  refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simp
  · have h2 := Nat.find_min hex (Nat.sub_lt h one_pos)
    push Not at h2
    have h3 : ⌊(1 - ε) * ((Nat.find hex : ℕ) : ℝ)⌋₊ ≤
        ⌊(1 - ε) * ((Nat.find hex - 1 : ℕ) : ℝ)⌋₊ + 1 := by
      rw [← Nat.floor_add_one (by positivity)]
      refine Nat.floor_le_floor ?_
      rw [Nat.cast_sub h]; push_cast; nlinarith
    omega

/-- `[tL] / L → t`. -/
private theorem tendsto_floor_mul_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L : ℕ ↦ (⌊t * L⌋₊ : ℝ) / L) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop

/-- The limit of `(1 + cε)^{-d}` as `ε → 0`. -/
private theorem tendsto_ofReal_one_div_pow (d : ℕ) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (1 + c * ε) ^ d)) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun ε : ℝ ↦ 1 / (1 + c * ε) ^ d) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have := ENNReal.tendsto_ofReal (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  simpa using this

/-- Any array of Fekete points has density one (proof of Theorem 3.3 and p. 521). -/
theorem IsFeketeArray.density_eq_one (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) :
    lowerDensity Z = 1 ∧ upperDensity Z = 1 := by
  have hlow : 1 ≤ lowerDensity Z := by
    refine le_of_tendsto (tendsto_ofReal_one_div_pow d 1) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε, hε1⟩
    rw [one_mul]
    have ht : 0 < 1 + ε := by linarith
    let m (i : Fin 2) (L : ℕ) : ℕ := ⌊(1 + ε) * L⌋₊ + i
    have hm (i : Fin 2) : Tendsto (m i) atTop atTop :=
      tendsto_atTop_mono (fun L ↦ Nat.le_add_right _ _)
        (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht))
    have hmt (i : Fin 2) : Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (1 + ε)) := by
      have := (tendsto_floor_mul_div ht.le).add
        (tendsto_const_div_atTop_nhds_zero_nat ((i : ℕ) : ℝ))
      rw [add_zero] at this
      refine this.congr fun L ↦ ?_
      simp only [m, Nat.cast_add, add_div]
    refine le_lowerDensity_of_comp hd ht hm hmt (Eventually.of_forall fun N ↦ ?_) fun i ↦ ?_
    · obtain ⟨L, h | h⟩ := exists_floor_add_eq hε hε1.le N
      · exact ⟨0, L, by simpa [m] using h⟩
      · exact ⟨1, L, by simpa [m] using h⟩
    rw [ENNReal.ofReal_one]
    refine theorem3_2_mz hd one_le_two
      (hZ.isMZ_comp hd (K := 1 + ε) hε (hm i) (fun L ↦ ?_) (fun L ↦ ?_) one_le_two)
    · have : ⌊(1 + ε) * (L : ℝ)⌋₊ = L + ⌊ε * L⌋₊ := by
        rw [add_mul, one_mul, add_comm, Nat.floor_add_natCast (by positivity), add_comm]
      simp only [m, this]
      omega
    · have h1 := Nat.floor_le (show 0 ≤ (1 + ε) * (L : ℝ) by positivity)
      have h2 : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      simp only [m, Nat.cast_add]
      linarith
  have hup : upperDensity Z ≤ 1 := by
    refine ge_of_tendsto (tendsto_ofReal_one_div_pow d (-1)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε, hε1⟩
    rw [neg_one_mul, ← sub_eq_add_neg]
    have ht : 0 < 1 - ε := by linarith
    have hm : Tendsto (fun L : ℕ ↦ ⌊(1 - ε) * L⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
    refine upperDensity_le_of_comp hd zero_le_one ht (ι := Unit) (fun _ ↦ hm)
      (fun _ ↦ tendsto_floor_mul_div ht.le) (Eventually.of_forall fun N ↦ ?_) fun _ ↦ ?_
    · obtain ⟨L, h⟩ := exists_floor_eq hε hε1 N
      exact ⟨(), L, h⟩
    rw [ENNReal.ofReal_one]
    exact theorem3_2_interpolating hd one_le_two (theorem2_3 hd hZ hε hε1 one_le_two)
  have h := lowerDensity_le_upperDensity Z
  exact ⟨le_antisymm (h.trans hup) hlow, le_antisymm hup (hlow.trans h)⟩

/-- The two density inequalities in the proof of Theorem 3.3, as printed: for all `L ≥ 1`. -/
theorem IsFeketeArray.exists_count_bounds (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) {ε : ℝ} (hε : 0 < ε) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      ∀ L : ℕ, 1 ≤ L → ∀ z : Sph d,
        (1 - ε) * (normSurface d).real (cap z (α / L)) ≤ Z.count L z (α / L) / dimPoly d L ∧
          Z.count L z (α / L) / dimPoly d L ≤ (1 + ε) * (normSurface d).real (cap z (α / L)) := by
  obtain ⟨η₁, hη₁, hη₁2, hle⟩ := exists_le_count hd hε
  obtain ⟨C₁, hsamp⟩ := exists_isSupSampling_of_isFekete hd (1 / η₁)
  obtain ⟨A₁, -, L₁, h₁⟩ := hle C₁
  obtain ⟨m₀, η₂, hη₂, -, hge⟩ := exists_count_le hd hε
  obtain ⟨C₂, hloc⟩ := exists_hasLocalizedLagrange_of_isFekete hd m₀ hη₂
  obtain ⟨A₂, -, L₂, h₂⟩ := hge C₂ 1 one_pos
  set L₀ := max L₁ L₂ + 1
  have : (0 : ℝ) < L₀ := by positivity
  refine ⟨max (max A₁ A₂) (4 * L₀), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun α hα L hL z ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hπ : (0 : ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  rw [le_div_iff₀ hπ, div_le_iff₀ hπ, mul_right_comm,
    mul_right_comm (1 + ε)]
  rcases lt_or_ge L L₀ with hsmall | hbig
  · have hr : Real.pi < α / L := by
      have h1 : (L : ℝ) ≤ L₀ := by exact_mod_cast hsmall.le
      have h2 : 4 ≤ α / L := by
        rw [le_div_iff₀ hL']
        linarith [(le_max_right _ _).trans hα]
      exact Real.pi_lt_four.trans_le h2
    have hcount : Z.count L z (α / L) = dimPoly d L := by
      rw [TriangularArray.count, cap_eq_univ z hr, ← (hZ L).card_eq]
      simp
    rw [hcount, cap_eq_univ z hr, probReal_univ, mul_one, mul_one]
    constructor <;> nlinarith
  have hk : ⌊η₁ * L⌋₊ ≤ L := Nat.floor_le_of_le (by nlinarith)
  have hK : (L : ℝ) ≤ 1 / η₁ * (⌊η₁ * L⌋₊ + 1) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη₁, mul_comm]
    exact (Nat.lt_floor_add_one _).le
  constructor
  · exact h₁ L (by omega) _ _
      (hsamp L ⌊η₁ * L⌋₊ (L - ⌊η₁ * L⌋₊) hK (by omega) _ _ (hZ L)) z (α / L)
      (by gcongr; exact (le_max_left _ _).trans ((le_max_left _ _).trans hα))
  · exact h₂ L (by omega) _ _ ((hZ L).isSepAt hd)
      (hloc L L _ (Nat.lt_floor_add_one _).le _ _ (hZ L)) z (α / L)
      (by gcongr; exact (le_max_right _ _).trans ((le_max_left _ _).trans hα))

/-- The densities of the perturbed arrays `𝒵([tL])` of an array of Fekete points are `t^d`. -/
theorem IsFeketeArray.density_perturb (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    {t : ℝ} (ht : 0 < t) : lowerDensity (Z.perturb t ht) = ENNReal.ofReal (t ^ d) ∧
      upperDensity (Z.perturb t ht) = ENNReal.ofReal (t ^ d) := by
  obtain ⟨hl, hu⟩ := hZ.density_eq_one hd
  have hm : Tendsto (fun L : ℕ ↦ ⌊t * L⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  have h1 : ENNReal.ofReal (t ^ d * 1) ≤ lowerDensity (Z.perturb t ht) :=
    le_lowerDensity_comp hd ht (by rw [ENNReal.ofReal_one, hl]) hm (tendsto_floor_mul_div ht.le)
  have h2 : upperDensity (Z.perturb t ht) ≤ ENNReal.ofReal (t ^ d * 1) :=
    upperDensity_comp_le hd zero_le_one ht (by rw [ENNReal.ofReal_one, hu]) hm
      (tendsto_floor_mul_div ht.le)
  rw [mul_one] at h1 h2
  have h := lowerDensity_le_upperDensity (Z.perturb t ht)
  exact ⟨le_antisymm (h.trans h2) h1, le_antisymm h2 (h1.trans h)⟩

/-- **Corollary 3.4**, Marcinkiewicz–Zygmund arrays: for every `ε > 0` there is a uniformly
separated array with densities `1 + ε` that is `L^p`-MZ for all `p ∈ [1, ∞]`. -/
theorem corollary3_4_mz (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : TriangularArray d, UniformlySeparated Z ∧ lowerDensity Z = ENNReal.ofReal (1 + ε) ∧
      upperDensity Z = ENNReal.ofReal (1 + ε) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → IsMZ p Z := by
  obtain ⟨ε', hε', hpow⟩ : ∃ x : ℝ, 0 < x ∧ (1 + x) ^ d = 1 + ε := by
    refine ⟨(1 + ε) ^ (d : ℝ)⁻¹ - 1, sub_pos.2 (Real.one_lt_rpow (by linarith) ?_), ?_⟩
    · have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    · rw [add_sub_cancel, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  obtain ⟨Z, hZ⟩ := exists_isFeketeArray hd
  have ht : 0 < 1 + ε' := by linarith
  have hden := hZ.density_perturb hd ht
  rw [hpow] at hden
  refine ⟨Z.perturb (1 + ε') ht, ?_, hden.1, hden.2, fun p hp ↦ theorem2_1 hd hZ hε' hp⟩
  refine UniformlySeparated.comp (hZ.uniformlySeparated hd) (K := 1 + ε') _ fun L ↦ ?_
  have := Nat.floor_le (show 0 ≤ (1 + ε') * (L : ℝ) by positivity)
  linarith

/-- **Corollary 3.4**, interpolating arrays: for `0 < ε < 1` there is a uniformly separated array
with densities `1 - ε` that is `L^p`-interpolating for all `p ∈ [1, ∞]`. -/
theorem corollary3_4_interpolating (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Z : TriangularArray d, UniformlySeparated Z ∧ lowerDensity Z = ENNReal.ofReal (1 - ε) ∧
      upperDensity Z = ENNReal.ofReal (1 - ε) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpolating p Z := by
  obtain ⟨ε', hε', hε'1, hpow⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (1 - x) ^ d = 1 - ε := by
    have h0 : (0 : ℝ) < (d : ℝ)⁻¹ := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have h1 : (1 - ε) ^ (d : ℝ)⁻¹ < 1 := Real.rpow_lt_one (by linarith) (by linarith) h0
    have h2 : 0 < (1 - ε) ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos (by linarith) _
    refine ⟨1 - (1 - ε) ^ (d : ℝ)⁻¹, by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  obtain ⟨Z, hZ⟩ := exists_isFeketeArray hd
  have ht : 0 < 1 - ε' := by linarith
  have hden := hZ.density_perturb hd ht
  rw [hpow] at hden
  refine ⟨Z.perturb (1 - ε') ht, ?_, hden.1, hden.2, fun p hp ↦ theorem2_3 hd hZ hε' hε'1 hp⟩
  refine UniformlySeparated.comp (hZ.uniformlySeparated hd) (K := 1 - ε') _ fun L ↦ ?_
  have := Nat.floor_le (show 0 ≤ (1 - ε') * (L : ℝ) by positivity)
  linarith

end FeketeSphere
