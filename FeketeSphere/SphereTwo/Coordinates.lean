/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.CapMeasure
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Spherical coordinates in `𝕊²` (M12)

`∫ g dσ = ∫_{-π}^{π} ∫_0^π g(φ, θ) sin θ dθ dφ`, and the measure of the caps of `𝕊²`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace FeketeSphere

/-- The point of `𝕊²` with longitude `φ` and colatitude `θ`. -/
def sphPt (φ θ : ℝ) : Sph 2 :=
  ⟨!₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ⟩

/-- The north pole. -/
def northPole : Sph 2 := sphPt 0 0

theorem inner_sphPt (φ θ φ' θ' : ℝ) :
    inner ℝ (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) (sphPt φ' θ' : EuclideanSpace ℝ (Fin 3)) =
      Real.sin θ * Real.sin θ' * Real.cos (φ - φ') + Real.cos θ * Real.cos θ' := by
  sorry

theorem geoDist_northPole_sphPt (φ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    geoDist northPole (sphPt φ θ) = θ := by
  sorry

theorem exists_sphPt_eq (u : Sph 2) : ∃ φ : ℝ, φ ∈ Ioc (-Real.pi) Real.pi ∧
    u = sphPt φ (geoDist northPole u) := by
  sorry

theorem continuous_sphPt : Continuous fun x : ℝ × ℝ ↦ sphPt x.1 x.2 := by
  sorry

/-- **Integration in spherical coordinates.** -/
theorem lintegral_surface_two {g : Sph 2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂(surface 2) = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  sorry

/-- The area of `𝕊²` is `4π`. -/
theorem surface_two_real_univ : (surface 2).real univ = 4 * Real.pi := by
  sorry

/-- The area of a cap of `𝕊²` is `2π(1 - cos r)`. -/
theorem surface_two_real_cap (z : Sph 2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ Real.pi) :
    (surface 2).real (cap z r) = 2 * Real.pi * (1 - Real.cos r) := by
  sorry

end FeketeSphere
