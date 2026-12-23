/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Fekete

/-!
# Separation of Fekete points (M05)

Reimer's bound `π / (2L) ≤ d(z_i, z_j)`, quoted in the paper (p. 516), from the inequality of
Bernstein and Szegő `f'² + L² f² ≤ L² M²` for real trigonometric polynomials (M. Riesz).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped Polynomial

namespace FeketeSphere

variable {d L n : ℕ}

/-- If a polynomial `q` of degree at most `N` is bounded by `M` on the unit circle, then
`|q'(z)| + |N q(z) - z q'(z)| ≤ N M` there. -/
theorem norm_eval_derivative_add_le {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖q.derivative.eval z‖ + ‖N * q.eval z - z * q.derivative.eval z‖ ≤ N * M := by
  sorry

/-- **The inequality of Bernstein and Szegő** for a real trigonometric polynomial `f` of degree at
most `L` with `|f| ≤ M`: `f'² + L² f² ≤ L² M²`. -/
theorem IsTrig.deriv_sq_add_le {f : ℝ → ℝ} (hf : IsTrig L fun t ↦ (f t : ℂ)) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (t : ℝ) : deriv f t ^ 2 + L ^ 2 * f t ^ 2 ≤ L ^ 2 * M ^ 2 := by
  sorry

/-- **M. Riesz**: a real trigonometric polynomial of degree at most `L`, bounded by `1` and with
`f(0) = 1`, has no zeros at distance less than `π / (2L)` from `0`. -/
theorem IsTrig.pi_div_two_le_of_eq_zero {f : ℝ → ℝ} (hf : IsTrig L fun t ↦ (f t : ℂ))
    (hM : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : 0 ≤ t) (hft : f t = 0) :
    Real.pi / 2 ≤ L * t := by
  sorry

/-- **Reimer's theorem**: Fekete points of degree `L ≥ 1` are at distance at least `π / (2L)`. -/
theorem IsFekete.pi_div_le_geoDist (hd : 1 ≤ d) (hL : 1 ≤ L) {z : Fin n → Sph d}
    (h : IsFekete L z) {i j : Fin n} (hij : i ≠ j) :
    Real.pi / (2 * L) ≤ geoDist (z i) (z j) := by
  sorry

/-- Fekete points of all degrees are separated with the constant `1`. -/
theorem IsFekete.isSepAt (hd : 1 ≤ d) {z : Fin n → Sph d} (h : IsFekete L z) :
    IsSepAt 1 L z := by
  sorry

/-- An array of Fekete points is uniformly separated. -/
theorem IsFeketeArray.uniformlySeparated (hd : 1 ≤ d) {Z : TriangularArray d}
    (h : IsFeketeArray Z) : UniformlySeparated Z := by
  sorry

end FeketeSphere
