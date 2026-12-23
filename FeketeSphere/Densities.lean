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
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FeketeSphere

variable {d : ℕ}

/-- Meaning of `D⁻(𝒵) ≥ a`. -/
theorem le_lowerDensity_iff (Z : TriangularArray d) {a : ℝ} :
    ENNReal.ofReal a ≤ lowerDensity Z ↔ ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
        (a - ε) * dimPoly d L * (normSurface d).real (cap z (α / L)) ≤ Z.count L z (α / L) := by
  sorry

/-- Meaning of `D⁺(𝒵) ≤ a`. -/
theorem upperDensity_le_iff (Z : TriangularArray d) {a : ℝ} (ha : 0 ≤ a) :
    upperDensity Z ≤ ENNReal.ofReal a ↔ ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
        (Z.count L z (α / L) : ℝ) ≤
          (a + ε) * dimPoly d L * (normSurface d).real (cap z (α / L)) := by
  sorry

theorem lowerDensity_le_upperDensity (Z : TriangularArray d) :
    lowerDensity Z ≤ upperDensity Z := by
  sorry

/-- **Theorem 3.2** (J. Marzo), first part: `D⁻(𝒵) ≥ 1` for an `L^p`-MZ array. The paper
assumes that the array is uniformly separated; this is not necessary. -/
theorem theorem3_2_mz (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsMZ p Z) : 1 ≤ lowerDensity Z := by
  sorry

/-- **Theorem 3.2** (J. Marzo), second part: `D⁺(𝒵) ≤ 1` for an `L^p`-interpolating
array. The paper assumes that the array is uniformly separated; this is always true
(`IsInterpolating.uniformlySeparated`). -/
theorem theorem3_2_interpolating (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsInterpolating p Z) : upperDensity Z ≤ 1 := by
  sorry

/-- Change of the degrees, lower density: if `m(L)/L → t`, then `D⁻(𝒵 ∘ m) ≥ t^d D⁻(𝒵)`. -/
theorem le_lowerDensity_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ht : 0 < t)
    (h : ENNReal.ofReal a ≤ lowerDensity Z) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    ENNReal.ofReal (t ^ d * a) ≤ lowerDensity (Z.comp m hm) := by
  sorry

/-- Change of the degrees, upper density: if `m(L)/L → t`, then `D⁺(𝒵 ∘ m) ≤ t^d D⁺(𝒵)`. -/
theorem upperDensity_comp_le (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 < t) (h : upperDensity Z ≤ ENNReal.ofReal a) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hmt : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    upperDensity (Z.comp m hm) ≤ ENNReal.ofReal (t ^ d * a) := by
  sorry

/-- The density of `𝒵` from those of finitely many arrays `𝒵 ∘ m_i` whose degrees cover all large
integers. -/
theorem le_lowerDensity_of_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ}
    (ht : 0 < t) {ι : Type*} [Finite ι] {m : ι → ℕ → ℕ} (hm : ∀ i, Tendsto (m i) atTop atTop)
    (hmt : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 t))
    (hcov : ∀ᶠ N : ℕ in atTop, ∃ i L, m i L = N)
    (h : ∀ i, ENNReal.ofReal a ≤ lowerDensity (Z.comp (m i) (hm i))) :
    ENNReal.ofReal (a / t ^ d) ≤ lowerDensity Z := by
  sorry

/-- The upper density of `𝒵` from those of finitely many arrays `𝒵 ∘ m_i` whose degrees cover all
large integers. -/
theorem upperDensity_le_of_comp (hd : 1 ≤ d) {Z : TriangularArray d} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 < t) {ι : Type*} [Finite ι] {m : ι → ℕ → ℕ} (hm : ∀ i, Tendsto (m i) atTop atTop)
    (hmt : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 t))
    (hcov : ∀ᶠ N : ℕ in atTop, ∃ i L, m i L = N)
    (h : ∀ i, upperDensity (Z.comp (m i) (hm i)) ≤ ENNReal.ofReal a) :
    upperDensity Z ≤ ENNReal.ofReal (a / t ^ d) := by
  sorry

/-- Any array of Fekete points has density one (proof of Theorem 3.3 and p. 521). -/
theorem IsFeketeArray.density_eq_one (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) :
    lowerDensity Z = 1 ∧ upperDensity Z = 1 := by
  sorry

/-- The two density inequalities in the proof of Theorem 3.3, as printed: for all `L ≥ 1`. -/
theorem IsFeketeArray.exists_count_bounds (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) {ε : ℝ} (hε : 0 < ε) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      ∀ L : ℕ, 1 ≤ L → ∀ z : Sph d,
        (1 - ε) * (normSurface d).real (cap z (α / L)) ≤ Z.count L z (α / L) / dimPoly d L ∧
          Z.count L z (α / L) / dimPoly d L ≤ (1 + ε) * (normSurface d).real (cap z (α / L)) := by
  sorry

/-- The densities of the perturbed arrays `𝒵([tL])` of an array of Fekete points are `t^d`. -/
theorem IsFeketeArray.density_perturb (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    {t : ℝ} (ht : 0 < t) : lowerDensity (Z.perturb t ht) = ENNReal.ofReal (t ^ d) ∧
      upperDensity (Z.perturb t ht) = ENNReal.ofReal (t ^ d) := by
  sorry

/-- **Corollary 3.4**, Marcinkiewicz–Zygmund arrays: for every `ε > 0` there is a uniformly
separated array with densities `1 + ε` that is `L^p`-MZ for all `p ∈ [1, ∞]`. -/
theorem corollary3_4_mz (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : TriangularArray d, UniformlySeparated Z ∧ lowerDensity Z = ENNReal.ofReal (1 + ε) ∧
      upperDensity Z = ENNReal.ofReal (1 + ε) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → IsMZ p Z := by
  sorry

/-- **Corollary 3.4**, interpolating arrays: for `0 < ε < 1` there is a uniformly separated array
with densities `1 - ε` that is `L^p`-interpolating for all `p ∈ [1, ∞]`. -/
theorem corollary3_4_interpolating (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Z : TriangularArray d, UniformlySeparated Z ∧ lowerDensity Z = ENNReal.ofReal (1 - ε) ∧
      upperDensity Z = ENNReal.ofReal (1 - ε) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpolating p Z := by
  sorry

end FeketeSphere
