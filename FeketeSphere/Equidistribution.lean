/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Densities

/-!
# Equidistribution of Fekete points (M11)

Theorem 3.3 of the paper. The density inequalities at the scale `α/L` are averaged over a fixed cap
(the convolution of the paper) and give `μ_L(B(z, r)) → σ̃(B(z, r))`; the convergence on all caps
implies the weak-* convergence, which the paper quotes from Blümlinger.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FeketeSphere

variable {d : ℕ}

theorem IsFeketeArray.isProbabilityMeasure_empirical {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) (L : ℕ) : IsProbabilityMeasure (Z.empirical L) := by
  sorry

theorem empirical_real_cap (Z : TriangularArray d) (L : ℕ) (z : Sph d) (r : ℝ) :
    (Z.empirical L).real (cap z r) = Z.count L z r / dimPoly d L := by
  sorry

theorem integral_empirical (Z : TriangularArray d) (L : ℕ) (f : C(Sph d, ℂ)) :
    ∫ u, f u ∂(Z.empirical L) = 1 / (dimPoly d L : ℂ) * ∑ j, f (Z.pt L j) := by
  sorry

/-- The convolution argument, lower bound: if `μ(B(v, ρ)) ≥ a σ̃(B(v, ρ))` for all `v`, then
`μ(B(z, r + ρ)) ≥ a σ̃(B(z, r))`. -/
theorem mul_cap_le_of_forall_cap (μ : Measure (Sph d)) [IsProbabilityMeasure μ] {a ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ v, a * (normSurface d).real (cap v ρ) ≤ μ.real (cap v ρ)) (z : Sph d)
    (r : ℝ) : a * (normSurface d).real (cap z r) ≤ μ.real (cap z (r + ρ)) := by
  sorry

/-- The convolution argument, upper bound: if `μ(B(v, ρ)) ≤ a σ̃(B(v, ρ))` for all `v`, then
`μ(B(z, r)) ≤ a σ̃(B(z, r + ρ))`. -/
theorem cap_le_mul_of_forall_cap (μ : Measure (Sph d)) [IsProbabilityMeasure μ] {a ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ v, μ.real (cap v ρ) ≤ a * (normSurface d).real (cap v ρ)) (z : Sph d)
    (r : ℝ) : μ.real (cap z r) ≤ a * (normSurface d).real (cap z (r + ρ)) := by
  sorry

/-- For a uniformly separated array the measure `μ_L` of the annuli
`B(z, r + ρ) ∖ B(z, r - ρ)` tends to `0` when `L → ∞` and `ρ → 0`, uniformly in `z`. -/
theorem UniformlySeparated.exists_empirical_annulus_le (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : UniformlySeparated Z) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Sph d,
      (Z.empirical L).real (cap z (r + ρ) \ cap z (r - ρ)) ≤ ε := by
  sorry

/-- `μ_L(B(z, r)) → σ̃(B(z, r))` for every spherical cap. -/
theorem IsFeketeArray.tendsto_empirical_cap (hd : 1 ≤ d) {Z : TriangularArray d}
    (hZ : IsFeketeArray Z) (z : Sph d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L ↦ (Z.empirical L).real (cap z r)) atTop
      (𝓝 ((normSurface d).real (cap z r))) := by
  sorry

/-- **Blümlinger**: the convergence on all the spherical caps implies the weak-* convergence. -/
theorem tendsto_integral_of_tendsto_cap {μ : ℕ → Measure (Sph d)}
    (hμ : ∀ L, IsProbabilityMeasure (μ L))
    (h : ∀ (z : Sph d) (r : ℝ), 0 < r →
      Tendsto (fun L ↦ (μ L).real (cap z r)) atTop (𝓝 ((normSurface d).real (cap z r))))
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ ∫ u, f u ∂(μ L)) atTop (𝓝 (∫ u, f u ∂(normSurface d))) := by
  sorry

/-- **Theorem 3.3.** For an array of Fekete points the measures `μ_L = π_L⁻¹ ∑_j δ_{z_{L,j}}`
converge in the weak-* topology to the normalized surface measure of `𝕊^d`. -/
theorem theorem3_3 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ ∫ u, f u ∂(Z.empirical L)) atTop (𝓝 (∫ u, f u ∂(normSurface d))) := by
  sorry

/-- **Theorem 3.3**, as the last formula of its proof:
`π_L⁻¹ ∑_j f(z_{L,j}) → σ(𝕊^d)⁻¹ ∫ f dσ`. -/
theorem theorem3_3_sum (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    (f : C(Sph d, ℂ)) :
    Tendsto (fun L ↦ 1 / (dimPoly d L : ℂ) * ∑ j, f (Z.pt L j)) atTop
      (𝓝 (1 / ((surface d).real univ : ℂ) * ∫ u, f u ∂(surface d))) := by
  sorry

end FeketeSphere
