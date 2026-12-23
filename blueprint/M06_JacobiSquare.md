# M06 Estimate (3) and the polynomial p
`P_n = jacobiPoly d n`, `θ = d(u,v)`, `P_n(⟨u,v⟩) = P_n(cos θ)` (`cos_geoDist`). `P_n(1) ≃ (n+1)^{d/2}` (`exists_eval_one_jacobiPoly_bounds` for `n ≥ 1`; `P_0 = 1`).
**Upper bound.** `n = 0`: the integral is `σ(𝕊^d)`. Let `n ≥ 1`, `θ' = π-θ = d(u,-v)` (`Real.arccos_neg`), `c` the constant of `exists_abs_eval_cos_jacobiPoly_le`. Then
`P_n(cos θ)² ≤ C n^d [(1+nθ)^{-(d+1)} + (1+nθ')^{-(d+1)}]`:
- `θ ≤ c/n` or `θ' ≤ c/n`: `P_n² ≤ P_n(1)² ≤ Cn^d` and `1+nθ ≤ 1+c` (resp. `θ'`);
- `c/n ≤ θ ≤ π/2`: `P_n² ≤ Cn^{-1} sin(θ/2)^{-(d+1)}cos(θ/2)^{-(d-1)} ≤ C'n^{-1}θ^{-(d+1)}` (`cos(θ/2) ≥ 1/2`, `sin(θ/2) ≥ θ/π`), and `1+nθ ≤ (1+1/c)nθ`;
- `θ ≥ π/2`, `θ' ≥ c/n`: `sin(θ/2) ≥ 1/2`, `cos(θ/2) = sin(θ'/2) ≥ θ'/π`: `P_n² ≤ Cn^{-1}θ'^{-(d-1)} ≤ C'n^{-1}θ'^{-(d+1)}`, as `θ' ≤ π`; then as before.
`|u-v| ≤ θ`, `|u+v| ≤ θ'`, and `∫(1+n|v-u|)^{-(d+1)}dσ(u) ≤ Cn^{-d}` by `AnalysisToolkit.lintegral_one_add_dist_div_rpow_le` with `ρ = 1/n`, `m = d+1`, `q = 2^d`, `B = Kn^{-d}` (`exists_surface_ball_le`, no restriction on the radius). Apply it at `v` and at `-v`.
(The lemma `exists_lintegral_kernel_le` does not serve: its exponent must be larger. The lemma of the toolkit is used in this way in `scratch/rv1_*.lean`, `rv_kernel`.)
**Lower bound.** For `n ≥ 1` let `G = (P_n/P_n(1))²`, degree ≤ `2n`, `G(1)=1`, `0 ≤ G ≤ 1` on `[-1,1]`: by `half_le_eval_zonal` (with `L = 2n`) `G(⟨u,v⟩) ≥ 1/2` if `|u-v| ≤ 1/(72n)`; so `∫P_n² ≥ ½P_n(1)² σ(ball v (1/(72n))) ≥ c n^d n^{-d}`. `n = 0`: `∫ = σ(𝕊^d)`.
**`peakPoly`.** `peakPoly d n (x) = (P_n(x)/P_n(1))²`; `|P_n(x)| ≤ P_n(1)` (`abs_eval_jacobiPoly_le_eval_one`). `∫ p = P_n(1)^{-2}∫P_n² ≤ C/(n+1)^d`.

## Implementation notes
- Upper bound of (3): one pointwise bound for `n ≥ 1`, `θ ∈ [0, π]`,
  `P_n(cos θ)² ≤ A n^d (1 + n min(θ, π - θ))^{-(d+1)}` (near the poles by `|P_n| ≤ P_n(1)`, elsewhere by
  Szegő's estimate with `sin(θ/2) cos(θ/2) ≥ min(θ, π - θ)/π`, both exponents weakened to `d + 1`), so
  that the two poles are treated at once: there is no split at `π / 2`.
- `peakPoly` is defined at the start of the file and its elementary properties are used in the lower bound.
- Integrability of continuous functions on the sphere is Tau Ceti's `Continuous.integrable_of_compactSpace`.
