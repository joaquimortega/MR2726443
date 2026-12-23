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
  sorry

/-- Sums over separated points of a kernel that decays: the exponent depends only on `d`, the
constant only on `d` and `δ`. -/
theorem exists_sum_kernel_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ u : Sph d,
      ∑ j, ((1 + L * dist u (z j)) ^ m₀)⁻¹ ≤ A := by
  sorry

/-- The part of the sum far from `u` is small. -/
theorem exists_sum_kernel_far_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ (u : Sph d) (s : ℝ), 0 < s →
      ∀ J : Finset (Fin n), (∀ j ∈ J, s ≤ L * geoDist u (z j)) →
        ∑ j ∈ J, ((1 + L * dist u (z j)) ^ m₀)⁻¹ ≤ A / s := by
  sorry

/-- Pointwise bound of `|Q|^p`, `p > 0`, by an average with a weight that decays. -/
theorem exists_norm_rpow_le_integral (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ Q ∈ polySpace d L, ∀ u : Sph d,
      ‖Q u‖ ^ p ≤ C * dimPoly d L *
        ∫ v, ‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹ ∂(surface d) := by
  sorry

/-- Nikolskii's inequality `‖Q‖_∞^p ≤ C π_L ∫ |Q|^p dσ`. -/
theorem exists_norm_rpow_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ Q ∈ polySpace d L,
      ‖Q‖ ^ p ≤ C * dimPoly d L * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by
  sorry

/-- **The Plancherel–Pólya inequality** for separated points. -/
theorem exists_plancherelPolya (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z → ∀ Q ∈ polySpace d L,
      ∑ j, ‖Q (z j)‖ ^ p ≤ C * dimPoly d L * ∫ v, ‖Q v‖ ^ p ∂(surface d) := by
  sorry

end FeketeSphere
