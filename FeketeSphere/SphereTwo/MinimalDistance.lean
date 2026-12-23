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

/-- `κ = 3.80925…`. -/
theorem kappa_bounds : 3.80925 < kappa ∧ kappa < 3.80926 := by
  sorry

/-- **L. Fejes Tóth**: among `n ≥ 3` points of `𝕊²` there are two at distance at most
`arccos ((cot² ω_n - 1)/2)`. -/
theorem fejesToth {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Sph 2) :
    ∃ i j, i ≠ j ∧ geoDist (x i) (x j) ≤ fejesTothBound n := by
  sorry

theorem dimPoly_two (L : ℕ) : dimPoly 2 L = (L + 1) ^ 2 := by
  sorry

/-- `L arccos ((cot² ω_L - 1)/2) ≤ κ`. -/
theorem mul_fejesTothBound_le {L : ℕ} (hL : 1 ≤ L) :
    L * fejesTothBound ((L + 1) ^ 2) ≤ kappa := by
  sorry

/-- The sequence `L arccos ((cot² ω_L - 1)/2)` is increasing (the arrow `↗` of p. 520). -/
theorem mul_fejesTothBound_le_succ {L : ℕ} (hL : 1 ≤ L) :
    L * fejesTothBound ((L + 1) ^ 2) ≤ ((L + 1 : ℕ) : ℝ) * fejesTothBound ((L + 2) ^ 2) := by
  sorry

/-- `L arccos ((cot² ω_L - 1)/2) → κ`. -/
theorem tendsto_mul_fejesTothBound :
    Tendsto (fun L : ℕ ↦ L * fejesTothBound ((L + 1) ^ 2)) atTop (𝓝 kappa) := by
  sorry

/-- Among Fekete points of degree `L ≥ 1` of `𝕊²` there are two at distance at most `κ/L`. -/
theorem IsFekete.exists_geoDist_le {L n : ℕ} (hL : 1 ≤ L) {z : Fin n → Sph 2}
    (hz : IsFekete L z) : ∃ i j, i ≠ j ∧ geoDist (z i) (z j) ≤ kappa / L := by
  sorry

/-- The uniform estimate of p. 521: for every `ε > 0` there is an `α` such that every cap of radius
`α/L` contains two Fekete points of degree `L` at distance at most `(κ + ε)/L`. -/
theorem IsFeketeArray.exists_geoDist_le {Z : TriangularArray 2} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) : ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : Sph 2, ∃ i j, i ≠ j ∧
      Z.pt L i ∈ cap z (α / L) ∧ Z.pt L j ∈ cap z (α / L) ∧
        geoDist (Z.pt L i) (Z.pt L j) ≤ (kappa + ε) / L := by
  sorry

end FeketeSphere
