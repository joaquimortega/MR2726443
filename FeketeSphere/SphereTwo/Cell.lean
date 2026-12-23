/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.SphereTwo.Coordinates

/-!
# Voronoi cells of separated points of `𝕊²` (M13)

Let the points `v, w_1, w_2, …` of `𝕊²` be at mutual distances at least `δ`. The part of the Voronoi
cell of `v` at distance less than `R` from `v`, where `R` is the circumradius of the equilateral
triangle of side `δ`, has area at least `2π(1 - π/(3A))`, where `A` is the angle of that triangle
(`le_surface_cell`). This gives Fejes Tóth's bound, and it replaces in the local estimate of the
paper the inequality of Molnár.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace FeketeSphere

/-- `A` is the angle and `R` the circumradius of the equilateral spherical triangle of side `δ`. -/
structure IsEquilateral (δ A R : ℝ) : Prop where
  /-- The side is between `0` and `2π/3`. -/
  side_mem : δ ∈ Ioo 0 (2 * Real.pi / 3)
  /-- The angle is between `π/3` and `π`. -/
  angle_mem : A ∈ Ioo (Real.pi / 3) Real.pi
  /-- The circumradius is between `0` and `π/2`. -/
  radius_mem : R ∈ Ioo 0 (Real.pi / 2)
  /-- The right triangle with hypotenuse `R`, leg `δ/2`, angles `A/2` and `π/3`. -/
  cos_mul_sin : Real.cos (δ / 2) * Real.sin (A / 2) = 1 / 2
  /-- The angle `A/2` in the same triangle. -/
  tan_mul_cos : Real.tan R * Real.cos (A / 2) = Real.tan (δ / 2)
  /-- The side in terms of the circumradius. -/
  cos_side : Real.cos δ = Real.cos R ^ 2 - Real.sin R ^ 2 / 2

theorem exists_isEquilateral {δ : ℝ} (hδ : δ ∈ Ioo 0 (2 * Real.pi / 3)) :
    ∃ A R, IsEquilateral δ A R := by
  sorry

/-- The circumradius is less than the side. -/
theorem IsEquilateral.radius_lt {δ A R : ℝ} (h : IsEquilateral δ A R) : R < δ := by
  sorry

/-- The spherical excess `3A - π`, which is the area of the triangle, is at least the area
`(√3/4) δ²` of the plane equilateral triangle. -/
theorem IsEquilateral.sq_le {δ A R : ℝ} (h : IsEquilateral δ A R) :
    √3 / 4 * δ ^ 2 ≤ 3 * A - Real.pi := by
  sorry

/-- Three points at distance at most `R` from `u`, one of them at distance less than `R`, are not at
mutual distances at least `δ`. -/
theorem IsEquilateral.not_three {δ A R : ℝ} (h : IsEquilateral δ A R) {u v w w' : Sph 2}
    (hv : geoDist u v ≤ R) (hw : geoDist u w < R) (hw' : geoDist u w' < R) (h₁ : δ ≤ geoDist v w)
    (h₂ : δ ≤ geoDist v w') : geoDist w w' < δ := by
  sorry

/-- The area of the part of the cap `B(v, R)` cut by the bisector of `v` and a point at distance
`2t`, for `δ/2 ≤ t < R`, is at most the fraction `ψ/(A/2)` of the area cut when `t = δ/2`, where
`ψ`, `cos ψ = tan t / tan R`, is half the angle of the arc that is cut. -/
theorem IsEquilateral.integral_segment_le {δ A R : ℝ} (h : IsEquilateral δ A R) {t ψ : ℝ}
    (ht : δ / 2 ≤ t) (htR : t < R) (hψ : ψ ∈ Ioo 0 (Real.pi / 2))
    (hcos : Real.tan R * Real.cos ψ = Real.tan t) :
    ∫ φ in (-ψ)..ψ, (Real.cos (Real.arctan (Real.tan t / Real.cos φ)) - Real.cos R) ≤
      2 * ψ * (Real.pi / (3 * A) - Real.cos R) := by
  sorry

/-- **The area of a truncated Voronoi cell.** -/
theorem IsEquilateral.le_surface_cell {δ A R : ℝ} (h : IsEquilateral δ A R) (v : Sph 2)
    (W : Finset (Sph 2)) (hv : ∀ w ∈ W, δ ≤ geoDist v w)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ geoDist w w') :
    2 * Real.pi * (1 - Real.pi / (3 * A)) ≤
      (surface 2).real {u | geoDist v u < R ∧ ∀ w ∈ W, geoDist v u < geoDist w u} := by
  sorry

/-- The cells of `n` points of `𝕊²` at mutual distances at least `δ`, contained in a set `S`
with a margin `R`: `n · 2π(1 - π/(3A)) ≤ σ(S)`. -/
theorem IsEquilateral.card_mul_le {δ A R : ℝ} (h : IsEquilateral δ A R) (V : Finset (Sph 2))
    (hV : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → δ ≤ geoDist v v') {S : Set (Sph 2)}
    (hVS : ∀ v ∈ V, cap v R ⊆ S) :
    V.card * (2 * Real.pi * (1 - Real.pi / (3 * A))) ≤ (surface 2).real S := by
  sorry

end FeketeSphere
