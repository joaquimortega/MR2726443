# M02 Isometries and caps
`σ(𝕊^d)` is finite and not zero (`surface_ne_zero`), so `σ̃` is a probability measure and `σ̃(s) = σ(s)/σ(𝕊^d)`.
- **`sphMap`**: `inner` is preserved by `T`. `measurePreserving_sphMap`: this is `measurePreserving_sphereMap` of `Sphere/Surface.lean`. `exists_mem_polySpace_sphMap`: if `Q = evalSph q`,
  then `Q∘T = evalSph (q∘T)`, `q∘T = aeval (fun i ↦ ∑_j T_{ij} X_j) q`, whose total degree is at most that of `q` (`MvPolynomial.totalDegree_aeval_le`, `TauCeti.Algebra.MvPolynomial.Degrees`, with `D = 1`; compare the proof of `exists_zonal_mem_polySpace` in `Sphere/Peak.lean`).
- **`exists_sphMap_eq`**: the reflection in the bisector of `u` and `v` (`Submodule.reflection_sub`: `(ℝ ∙ (v - w))ᗮ.reflection v = w` if `‖v‖ = ‖w‖`); this is used in the private `surface_ball_eq`.
- **Caps**: `cap (T u) r = T(cap u r)`, so the measure does not depend on the centre. Positive: `surface_cap_ne_zero`. `cap u r = univ` for `r > π`: `geoDist_le_pi`. Bounds `≃ r^d`: `ball u (r/2) ⊆ cap u r ⊆ ball u r`
  (`ball_half_subset_cap`, `cap_subset_ball`) and `exists_surface_ball_bounds` (radii ≤ 2; for `2 < r ≤ 4`, `cap u r` contains `cap u 2` and has measure at most 1, and `r^d` is between `2^d` and `4^d`).
- **`exists_normSurface_cap_le_mul`**: `exists_surface_cap_diff_le` with `η₁ = η/(1+η)`: `σ(B_r) ≤ σ(B_{(1-t)r}) + η₁σ(B_r)`, so `σ(B_r) ≤ (1+η)σ(B_{(1-t)r}) ≤ (1+η)σ(B_{r'})`.
- **Continuity in `r`**: let `f(s) = σ̃(B(u,s))`, monotone. Given `η`, take `t`. If `(1-t)r ≤ s ≤ r` then `f(s) ≤ f(r) ≤ (1+η)f(s)`; if `r ≤ s ≤ r/(1-t)` then `f(r) ≤ f(s) ≤ (1+η)f(r)`. As `f ≤ 1`, `|f(s)-f(r)| ≤ η` for `s` near `r`.
- **Averages**: `#{j | w_j∈B(u,r)} = ∑_j 1_{B(u,r)}(w_j) = ∑_j 1_{B(w_j,r)}(u)`; integrate in `u`. There is `u₀` with value at least the mean (`MeasureTheory.exists_integral_le` / `exists_le_integral` for probability measures), and an isometry `T` with
  `T u₀ = u`; `T w_j ∈ B(u,r) ↔ w_j ∈ B(u₀,r)`.

## Implementation notes

* SIMPLIFICATION: `exists_normSurface_cap_bounds` needs no separate case `2 < r ≤ 4`: the lower
  bound uses the ball of radius `r / 2 ≤ 2`, the upper bound `exists_surface_ball_le`, which holds
  for every radius.
* `continuousAt_normSurface_cap` does not use the monotonicity of the measure of the caps:
  `exists_normSurface_cap_le_mul` is applied in both directions.
