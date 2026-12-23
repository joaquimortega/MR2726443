/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.WeightedInterpolation

/-!
# Fekete arrays, Marcinkiewicz–Zygmund arrays and interpolating arrays (M08)

Theorems 2.1 and 2.3 of the paper. Theorem 2.1 is proved for the arrays `𝒵(m(L))` with any degrees
`L + [εL] ≤ m(L) ≤ K(L + 1)`: in the proof of Theorem 3.3 the degrees `[(1 + ε)L]` are not enough,
because they skip some integers.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace FeketeSphere

variable {d : ℕ}

/-- **Theorem 2.1**, for general degrees. -/
theorem IsFeketeArray.isMZ_comp (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    {ε K : ℝ} (hε : 0 < ε) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hm₁ : ∀ L : ℕ, L + ⌊ε * L⌋₊ ≤ m L) (hm₂ : ∀ L : ℕ, (m L : ℝ) ≤ K * (L + 1)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : IsMZ p (Z.comp m hm) := by
  sorry

/-- **Theorem 2.1.** If `𝒵` is an array of Fekete points and `ε > 0`, then
`𝒵_ε = {𝒵([(1 + ε)L])}` is an `L^p`-Marcinkiewicz–Zygmund array for `1 ≤ p ≤ ∞`. -/
theorem theorem2_1 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsMZ p (Z.perturb (1 + ε) (by linarith)) := by
  sorry

/-- **Theorem 2.3.** If `𝒵` is an array of Fekete points and `0 < ε < 1`, then
`𝒵_{-ε} = {𝒵([(1 - ε)L])}` is an `L^p`-interpolating array for `1 ≤ p ≤ ∞`. -/
theorem theorem2_3 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating p (Z.perturb (1 - ε) (by linarith)) := by
  sorry

/-- The array `𝒵(m(L))` is uniformly separated if `𝒵` is and `m(L) ≤ K(L + 1)`. -/
theorem UniformlySeparated.comp {Z : TriangularArray d} (hZ : UniformlySeparated Z) {K : ℝ}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hm₂ : ∀ L : ℕ, (m L : ℝ) ≤ K * (L + 1)) :
    UniformlySeparated (Z.comp m hm) := by
  sorry

end FeketeSphere
