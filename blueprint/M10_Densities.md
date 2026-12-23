# M10 Densities
1. **`le_lowerDensity_iff`.** For `α > 0`, `L ≥ 1`: `B = B(z,α/L)`, `0 < σ̃(B) < ∞`, `0 < π_L`, so `densityQuotient ≥ ofReal b ↔ bπ_Lσ̃(B) ≤ count` for `b ≥ 0` (`ENNReal.le_div_iff_mul_le`; for `b<0` both true).
   (→) If `a-ε < 0` trivial. Otherwise `ofReal(a-ε) < ofReal a ≤ liminf_α liminf_L inf_z`; `eventually_lt_of_lt_liminf` twice. (←) For every `ε>0`: `ofReal(a-ε) ≤ liminf…` (`le_liminf_of_le`); let `ε→0`. In (→) take `α₀ ≥ 1`; in (←) only `α ≥ max(α₀,1)` is used.
   `upperDensity_le_iff` is similar with `limsup`. `lower ≤ upper`: `⨅ ≤ ⨆` (nonempty), `liminf ≤ limsup`, monotone.
2. **Theorem 3.2, MZ.** By `le_lowerDensity_iff` with `a=1`: given `ε`, take `η` from `exists_le_count`, `C` from `IsMZ.exists_isSupSampling` (`M = L-[ηL]`, `k=[ηL]`), then `A, L₀`; `α₀ = A`. **Interpolating**: `exists_count_le` and `exists_hasLocalizedLagrange`; `IsSepAt` is the definition of uniform separation (`IsInterpolating.uniformlySeparated`).
3. **`le_lowerDensity_comp`.** If `a ≤ 0` the left side is `0`. Let `a>0`. `N = m(L)`. Given `ε`, choose `η, ε₁` small, `τ` from `exists_normSurface_cap_le_mul` for `η`. Let `α₀'` be the threshold for `𝒵` and `ε₁`, and `α` large. Put `α'' = αt(1-τ/2)`, `≥ α₀'`. For large `N`, `count ≥ (a-ε₁)π_Nσ̃(B(z,α''/N))`. As `N/L → t`, for large `L`: `(1-τ)α/L ≤ α''/N ≤ α/L`.
   So `#(𝒵(N)∩B(z,α/L)) ≥ (a-ε₁)π_Nσ̃(B(z,α''/N)) ≥ (a-ε₁)(1+η)^{-1}π_Nσ̃(B(z,α/L))` (if `a > ε₁`), and `π_N/π_L → t^d`. The constant tends to `at^d` when `ε₁, η → 0`. **Upper**: `α'' = αt(1+τ/4)`-type radius, larger than `αN/L` and with `(1-τ)α''/N ≤ α/L`.
4. **`le_lowerDensity_of_comp`.** Given `ε`; for each `i` a threshold `α₀(i)`, take the maximum. Let `α` be large, `α₁ = (α/t)(1-τ/2)`. For each `i` and `L ≥ L₁(i)`, with `N = m_i(L)`: `(1-τ)α/N ≤ α₁/L ≤ α/N` and `#(𝒵(N)∩B(z,α₁/L)) ≥ (a-ε₁)π_Lσ̃(B(z,α₁/L))`; `π_L/π_N → t^{-d}`.
   Every large `N` is `m_i(L)` with `L ≥ max L₁(i)`: `N` larger than all the `m_i(L')`, `L' < max L₁`. The upper density in the same way. (State a common private lemma for 3 and 4: two arrays of counts at comparable radii.)
5. **Fekete arrays have density 1** (paper, proof of Theorem 3.3). Lower: for `0<ε≤1` the arrays `m_0(L) = [(1+ε)L]` and `m_1 = m_0+1` are MZ (`isMZ_comp`, `p=2`) so their lower density is at least 1 (Theorem 3.2). `m_0(L+1)-m_0(L) ≤ 2`, `m_0(0)=0`, so every integer is a value of `m_0` or `m_1`. By 4,
   `D⁻(𝒵) ≥ (1+ε)^{-d}`; `ε→0`. (*The paper uses only `m_0`, which skips integers.*) Upper: `[(1-ε)L]` takes all integer values (the increments are 0 or 1), it is interpolating (Theorem 2.3), so `D⁺(𝒵) ≤ (1-ε)^{-d}`. Finally `D⁻ ≤ D⁺`.
6. **`exists_count_bounds`** (the inequalities for all `L`). The set `𝒵(L)` satisfies the hypotheses of `exists_le_count` (M09.3, `N=L`, `k=[ηL]`, `L ≤ K(k+1)`) and of `exists_count_le` (M09.2, separation 1) for all `L`; so the inequalities hold for `L ≥ L₀`, `r=α/L`, `α ≥ A`. If moreover `α ≥ 4L₀`, for `1 ≤ L < L₀` the cap is the whole sphere, `count = π_L`, `σ̃ = 1`.
7. **`density_perturb`**: 3 with `a=1`, `m=[tL]`, and `D⁻ ≤ D⁺`. **Corollary 3.4**: `t = (1+ε)^{1/d} = 1+ε'`, `ε'>0`: Theorem 2.1, density `t^d = 1+ε`; `t = (1-ε)^{1/d} = 1-ε'`, `0<ε'<1`: Theorem 2.3. (*With `𝒵_ε = 𝒵([(1+ε)L])` the density is `(1+ε)^d`, not `1+ε`.*)

## Implementation notes
* Items 3 and 4 use the private lemmas `lower_transfer` and `upper_transfer`, and item 4 also
  `eventually_of_cover`.
* Item 5: the two sequences are indexed by `Fin 2`.
* NOTEBOOK: the sequence `[(1+ε)L]` of the paper skips integers; `[(1+ε)L] + 1` is used too.
* NOTEBOOK: the density of `𝒵([(1+ε)L])` is `(1+ε)^d`, not `1+ε`.
* SIMPLIFICATION: `density_eq_one` also follows from `exists_count_bounds`, whose proof does not use
  Theorems 2.1, 2.3 and 3.2.
* `theorem3_2_mz` and `theorem3_2_interpolating` do not assume uniform separation.
* `[tL]/L → t` is `tendsto_floor_mul_div` of M09.
