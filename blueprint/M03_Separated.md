# M03 Separated points
1. **`exists_sum_kernel_le`.** `L ≥ 1`. Let `ρ = min(δ,1)/(8L)`. If `z` is separated, then `|z_j-z_k| ≥ d(z_j,z_k)/2 ≥ δ/(2(L+1)) ≥ δ/(4L)`, so the balls `B_j` with centre `z_j` and radius `ρ` (chordal) are disjoint. For `v∈B_j`,
   `1+L|u-v| ≤ 2(1+L|u-z_j|)`, so `(1+L|u-z_j|)^{-m} ≤ 2^m(1+L|u-v|)^{-m}`; integrate over `B_j` and divide by `σ(B_j) ≥ c ρ^d` (`exists_surface_ball_bounds`):
   `∑_j (1+L|u-z_j|)^{-m} ≤ 2^m (cρ^d)^{-1} ∫ (1+L|u-v|)^{-m} dσ(v)`. By `exists_lintegral_kernel_le` with the doubling measure `σ` (`exists_mDoubling_surface`) and `s = 1/L`, for `m ≥ m₀(d)` the integral is at most
   `A σ(ball u (1/L)) ≤ A C L^{-d}`. The factors `L^d` cancel. For `L = 0` the terms are `1` and we need a bound for `n`: `IsSepAt δ 0 z` implies that the points are at distance ≥ `δ`; so it implies `IsSepAt δ 1 z`
   (`δ/2 ≤ δ/1`), and the case `L = 1` bounds `∑_j (1+|u-z_j|)^{-m} ≥ n 3^{-m}`.
2. **`exists_sum_kernel_far_le`** with `m₀+1`: for `j∈J`, `1+L|u-z_j| ≥ L d(u,z_j)/2 ≥ s/2`, so the term is at most `(2/s)(1+L|u-z_j|)^{-m₀}`. `A' = 2A`.
3. **`exists_norm_rpow_le_integral`.** `L ≥ 1`: `exists_peak_mul_le` with `μ = σ`: `J(u) = 1`, so `|Q(u)|^p ≤ ‖QJ‖^p ≤ A σ(ball u (1/L))⁻¹ ∫ |Q|^p (1+L|u-v|)^{-m} dσ`, and `σ(ball u (1/L))⁻¹ ≤ c⁻¹L^d ≤ C π_L`.
   (`∫⁻` to `∫`: the integrand is continuous and nonnegative.) `L = 0`: `Q` is constant (`exists_eq_const_of_mem_polySpace_zero`), `C ≥ 1/σ(𝕊^d)`, `π_0 ≥ 1`.
4. **`exists_norm_rpow_le`**: take `u` with `|Q(u)| = ‖Q‖` (`exists_norm_eq`) and drop the weight (`≤ 1`).
5. **`exists_plancherelPolya`**: sum 3 (with `m = m₀`) over `u = z_j`, exchange sum and integral, and use 1 with `dist` symmetric: `∑_j |Q(z_j)|^p ≤ Cπ_L∫|Q(v)|^p ∑_j(1+L|z_j-v|)^{-m₀} dσ(v) ≤ C A π_L ∫|Q|^p`.

## Implementation notes

* SIMPLIFICATION: in `exists_sum_kernel_le` the factors `L^d` are not computed. The doubling
  property and the comparison of balls of the same radius give
  `σ(B(u, 1/L)) ≤ K σ(B(z_j, ρ))` (`exists_surface_ball_one_div_le`), and this common factor is
  cancelled. The radius is `ρ = min(δ, 1)/(8L)`.
* SIMPLIFICATION: `exists_norm_rpow_le` is the case `m = 0` of `exists_norm_rpow_le_integral`.
