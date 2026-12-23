# M06 Estimate (3) and the polynomial p
`P_n = jacobiPoly d n`, `θ = d(u,v)`, `P_n(⟨u,v⟩) = P_n(cos θ)` (`cos_geoDist`). `P_n(1) ≃ (n+1)^{d/2}` (`exists_eval_one_jacobiPoly_bounds` for `n ≥ 1`; `P_0 = 1`).
**Upper bound.** For `n = 0`, or `n` below a fixed `n₀(d)`: `|P_n| ≤ P_n(1) ≤ C`. For `n ≥ n₀` divide the sphere in three parts with the constant `c` of `exists_abs_eval_cos_jacobiPoly_le`:
- `θ ≤ c/n`: `P_n² ≤ P_n(1)² ≤ Cn^d` and the measure is at most `C(c/n)^d`.
- `θ ≥ π - c/n`: `P_n² ≤ C n^{d-2}` for `cos θ ≤ -1/d` (`abs_eval_jacobiPoly_le_abs_eval_neg_one`, `exists_abs_eval_neg_one_jacobiPoly_le`), true here if `n` is large when `d ≥ 2`; for `d = 1` `-1/d = -1`, but `P_n² ≤ P_n(1)² ≤ Cn` and the measure is `≤ C/n`: in all
  cases `P_n² ≤ Cn^d` and measure `≤ Cn^{-d}` are enough, no need of the better bound.
- `c/n ≤ θ ≤ π-c/n`: `P_n² ≤ C n^{-1} sin(θ/2)^{-(d+1)} cos(θ/2)^{-(d-1)}`. If `θ ≤ π/2`, `cos(θ/2) ≥ 1/2` and `sin(θ/2) ≥ θ/π`: `P_n² ≤ C n^{-1}θ^{-(d+1)}`; on the ring `2^kc/n ≤ θ < 2^{k+1}c/n` the integral is at most `C n^{-1}(2^k/n)^{-(d+1)}(2^{k+1}/n)^d = C2^{-k}`; sum over `k`.
  If `θ ≥ π/2`, put `θ' = π-θ = d(u,-v)`: `sin(θ/2) ≥ 1/2`, `cos(θ/2) = sin(θ'/2) ≥ θ'/π`: `P_n² ≤ Cn^{-1}θ'^{-(d-1)}`, and on the ring `2^{-k-1}π ≤ θ' < 2^{-k}π` around `-v` the integral is at most `Cn^{-1}2^{k(d-1)}2^{-kd} = Cn^{-1}2^{-k}`.
  A cleaner form of both sums: `∫ θ^{-a} 1_{θ ≥ s} dσ ≤ C s^{d-a}` for `a > d` and `∫θ^{-a}dσ ≤ C` for `0 ≤ a < d`, two private lemmas by dyadic rings with the cap bounds of M02; or the kernel lemma `exists_lintegral_kernel_le`/`AnalysisToolkit` for the first one.
**Lower bound.** For `n ≥ 1` let `G = (P_n/P_n(1))²`, degree ≤ `2n`, `G(1)=1`, `0 ≤ G ≤ 1` on `[-1,1]`: by `half_le_eval_zonal` (with `L = 2n`) `G(⟨u,v⟩) ≥ 1/2` if `|u-v| ≤ 1/(72n)`; so `∫P_n² ≥ ½P_n(1)² σ(ball v (1/(72n))) ≥ c n^d n^{-d}`. `n = 0`: `∫ = σ(𝕊^d)`.
**`peakPoly`.** `peakPoly d n (x) = (P_n(x)/P_n(1))²`; `|P_n(x)| ≤ P_n(1)` (`abs_eval_jacobiPoly_le_eval_one`). `∫ p = P_n(1)^{-2}∫P_n² ≤ C/(n+1)^d`.
