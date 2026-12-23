/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Sphere.Harmonics

/-!
# The dimension of `Π_L` (M01)

`π_L = (d + 2L)/d · C(d + L - 1, L) ≃ L^d` (p. 513 of the paper), and `π_{m(L)} / π_L → t^d` when
`m(L)/L → t`.
-/

@[expose] public noncomputable section

open Filter Module
open scoped Topology

namespace FeketeSphere

variable {d : ℕ}

instance finiteDimensional_polySpace (d L : ℕ) : FiniteDimensional ℂ (polySpace d L) := by
  sorry

theorem dimPoly_pos (d L : ℕ) : 0 < dimPoly d L := by
  sorry

theorem dimPoly_mono (d : ℕ) : Monotone (dimPoly d) := by
  sorry

/-- `π_0 = 1`. -/
theorem dimPoly_zero (d : ℕ) : dimPoly d 0 = 1 := by
  sorry

/-- The restrictions to the sphere of the harmonic polynomials of degree `ℓ` form a space of the
same dimension. -/
theorem finrank_harmonicSpace (d l : ℕ) : finrank ℂ (harmonicSpace d l) =
    finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) := by
  sorry

/-- `π_L` is the sum of the dimensions of the spaces of spherical harmonics of degree at most
`L`. -/
theorem dimPoly_eq_sum (hd : 1 ≤ d) (L : ℕ) :
    dimPoly d L = ∑ l ∈ Finset.range (L + 1), finrank ℂ (harmonicSpace d l) := by
  sorry

/-- `π_L = (d + 2L)/d · C(d + L - 1, L)`. -/
theorem dimPoly_eq (hd : 1 ≤ d) (L : ℕ) :
    (dimPoly d L : ℝ) = (d + 2 * L) / d * ((d + L - 1).choose L : ℝ) := by
  sorry

/-- `π_L ≃ (L + 1)^d`. -/
theorem exists_dimPoly_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ,
    c * ((L : ℝ) + 1) ^ d ≤ dimPoly d L ∧ (dimPoly d L : ℝ) ≤ C * ((L : ℝ) + 1) ^ d := by
  sorry

/-- `π_L / L^d → 2 / d!`. -/
theorem tendsto_dimPoly_div_pow (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ) / (L : ℝ) ^ d) atTop (𝓝 (2 / d.factorial)) := by
  sorry

/-- If `m(L) / L → t`, then `π_{m(L)} / π_L → t^d`. -/
theorem tendsto_dimPoly_div (hd : 1 ≤ d) {m : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hm : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (dimPoly d (m L) : ℝ) / dimPoly d L) atTop (𝓝 (t ^ d)) := by
  sorry

end FeketeSphere
