/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Sphere.Annulus

/-!
# Isometries of the sphere and the measure of the caps (M02)

The group of isometries is transitive and preserves `d(u, v)`, `σ` and `Π_L`. Hence the measure of a
cap does not depend on its centre; by `FeketeSphere.exists_surface_cap_diff_le` it changes little
when the radius does. The averaging lemmas `exists_le_card_mem_cap` and `exists_card_mem_cap_le`
give, for a finite set of `n` points, caps of radius `r` with at least (at most) `n σ̃(B(r))` of
them.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace FeketeSphere

variable {d : ℕ}

instance isProbabilityMeasure_normSurface (d : ℕ) : IsProbabilityMeasure (normSurface d) := by
  sorry

theorem normSurface_real_eq (s : Set (Sph d)) :
    (normSurface d).real s = (surface d).real s / (surface d).real univ := by
  sorry

theorem surface_real_univ_pos (d : ℕ) : 0 < (surface d).real univ := by
  sorry

/-- A linear isometry of `ℝ^{d+1}` acts on the sphere. -/
def sphMap (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : Sph d) : Sph d := ⟨T u, by simp⟩

theorem geoDist_sphMap (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u v : Sph d) : geoDist (sphMap T u) (sphMap T v) = geoDist u v := by
  sorry

theorem sphMap_symm_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (u : Sph d) :
    sphMap T.symm (sphMap T u) = u := by
  sorry

theorem measurePreserving_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphMap T) (surface d) (surface d) := by
  sorry

theorem exists_mem_polySpace_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {L : ℕ}
    {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ R ∈ polySpace d L, ∀ u, R u = Q (sphMap T u) := by
  sorry

/-- The isometries are transitive on the sphere. -/
theorem exists_sphMap_eq (u v : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T u = v := by
  sorry

/-- The measure of a cap does not depend on its centre. -/
theorem normSurface_cap_eq (u v : Sph d) (r : ℝ) :
    (normSurface d).real (cap u r) = (normSurface d).real (cap v r) := by
  sorry

theorem normSurface_cap_pos (u : Sph d) {r : ℝ} (hr : 0 < r) :
    0 < (normSurface d).real (cap u r) := by
  sorry

theorem cap_eq_univ (u : Sph d) {r : ℝ} (hr : Real.pi < r) : cap u r = univ := by
  sorry

/-- `σ̃(B(u, r)) ≃ r^d`. -/
theorem exists_normSurface_cap_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (u : Sph d) (r : ℝ), 0 < r → r ≤ 4 →
      c * r ^ d ≤ (normSurface d).real (cap u r) ∧ (normSurface d).real (cap u r) ≤ C * r ^ d := by
  sorry

/-- The measure of a cap changes little when its radius is multiplied by a number close to `1`,
uniformly in the radius. -/
theorem exists_normSurface_cap_le_mul (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (r r' : ℝ), 0 < r → (1 - t) * r ≤ r' →
      (normSurface d).real (cap u r) ≤ (1 + η) * (normSurface d).real (cap u r') := by
  sorry

/-- The measure of a cap is a continuous function of its radius `r > 0`. -/
theorem continuousAt_normSurface_cap (hd : 1 ≤ d) (u : Sph d) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s ↦ (normSurface d).real (cap u s)) r := by
  sorry

/-- Averages over the centre of a cap: `∫ #{j | w_j ∈ B(u, r)} dσ̃(u) = n σ̃(B(r))`. -/
theorem integral_card_mem_cap {n : ℕ} (w : Fin n → Sph d) (r : ℝ) (v : Sph d) :
    ∫ u, (Nat.card {j // w j ∈ cap u r} : ℝ) ∂(normSurface d) =
      n * (normSurface d).real (cap v r) := by
  sorry

/-- After an isometry, a given cap has at least the mean number of points. -/
theorem exists_le_card_mem_cap {n : ℕ} (w : Fin n → Sph d) (u : Sph d) (r : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      n * (normSurface d).real (cap u r) ≤ Nat.card {j // sphMap T (w j) ∈ cap u r} := by
  sorry

/-- After an isometry, a given cap has at most the mean number of points. -/
theorem exists_card_mem_cap_le {n : ℕ} (w : Fin n → Sph d) (u : Sph d) (r : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      (Nat.card {j // sphMap T (w j) ∈ cap u r} : ℝ) ≤ n * (normSurface d).real (cap u r) := by
  sorry

/-- The geodesic distance is continuous in both variables. -/
theorem continuous_geoDist_prod : Continuous fun x : Sph d × Sph d ↦ geoDist x.1 x.2 := by
  sorry

end FeketeSphere
