# M09 Comparison of sets of points (tools for Theorem 3.2)
The proof of Marzo ([7, Theorem 1.6]) uses concentration operators as in Landau's work. This one uses only the polynomials of Theorem 2.1; it is recorded in the notebook.
1. **`exists_card_le`.** `m₀` from `exists_sum_kernel_far_le`. Let `I = {i | w_i∈B(u,r)}`, `J = {j | z_j∈B(u,r+s/L)}` and suppose `|I| > |J|`. The linear map `ℂ^I → ℂ^J`, `c ↦ (∑_{i∈I}c_iF_i(z_j))_{j∈J}` has a kernel: there is `c ≠ 0` with `f = ∑_{i∈I}c_iF_i ∈ Π_M` zero at
   `z_j`, `j∈J` (`LinearMap.exists_ne_zero…`, `LinearMap.ker_ne_bot_of_finrank_lt`, or `Matrix.exists_mulVec_eq_zero_iff…`). Let `|c_{i₀}|` be the largest, `>0`. `f(w_{i₀}) = c_{i₀}`, so `|c_{i₀}| ≤ ‖f‖ ≤ C₂ max_j|f(z_j)|`. If `j∈J` the value is 0. If `j∉J` and `i∈I`,
   `d(z_j,w_i) ≥ d(u,z_j)-d(u,w_i) > s/L` (`geoDist_triangle`), so `|f(z_j)| ≤ |c_{i₀}|∑_{i∈I}|F_i(z_j)| ≤ |c_{i₀}| C₁ ∑_{i∈I}(1+L|z_j-w_i|)^{-m₀} ≤ |c_{i₀}|C₁A/s`. With `s > |C₁C₂|A` this is a contradiction. (`C₂ ≤ 0` is impossible or trivial: replace the constants by `max(·,1)`; both predicates are monotone in the constant.)
2. **Fekete points, localized functions**: `F_i = ℓ_iJ_i`, `J_i ∈ Π_k` the peak at `w_i` of `exists_peak` with exponent `m`: `|F_i(u)| ≤ C(1+k|u-w_i|)^{-m}`; and `1+Lx ≤ (1+2/η)(1+kx)` for `0 ≤ x ≤ 2` since `L ≤ (k+1)/η`: `Lx ≤ (kx+x)/η ≤ (kx+2)/η`.
3. **Fekete points, sampling**: for `f∈Π_M`, `f = Q[(f(z_j))]` (`eq_weightedSum`) and `exists_norm_weightedSum_le`.
4. **`IsMZ.exists_isSupSampling`.** `p = ∞`: definition, `Π_M ⊆ Π_L`. `p < ∞`: let `|f(u)| = ‖f‖`, `J(v) = p(⟨v,u⟩)`, `p = peakPoly d ⌊k/2⌋`, `J∈Π_k`, `J(u)=1`, `0≤J≤1`, `g = fJ ∈ Π_L`. Nikolskii (`exists_norm_rpow_le`) and the right MZ inequality:
   `‖f‖^p = |g(u)|^p ≤ Cπ_L∫|g|^p ≤ C'∑_j|f(z_j)|^p J(z_j)^p ≤ C' max_j|f(z_j)|^p ∑_jJ(z_j)^p`; and by the *left* MZ inequality for `J ∈ Π_L`, `∑_jJ(z_j)^p ≤ Cπ_L∫J^p ≤ Cπ_L∫J ≤ C''` (`exists_integral_peakPoly_le`). Take roots. No separation is needed. Complete in Lean: `mz_sampling` in `scratch/rv2_b.lean`.
5. **`IsInterpolating.exists_lagrange`.** For `L` and `j` let `a(L,j)` be the infimum, in `ℝ≥0∞`, of `N(f)` over the `f∈Π_L` with `f(z_k)=δ_{jk}`, where `N(f) = π_L∫|f|^p` (`p<∞`) or `‖f‖` (`p=∞`). For every `L` with `m_L ≥ 1` let `j(L)` maximize `a(L,·)`. Apply Definition 1.2 to
   `c_{L,j(L)} = π_L^{1/p}` (or `1` if `p=∞`), other values `0`: `π_L⁻¹∑|c|^p = 1`. We get `Q_L` with `∫|Q_L|^p ≤ B`; `f = π_L^{-1/p}Q_L` interpolates `δ_{j(L)}` and `N(f) ≤ B`. So `a(L,j) ≤ a(L,j(L)) ≤ B` for all `L, j`, and there is `f` with `N(f) ≤ B+1`; by Nikolskii `‖f‖^p ≤ C(B+1)`.
   **`uniformlySeparated`**: `f` with `f(z_j)=1`, `f(z_k)=0`, `‖f‖≤C`: `1 ≤ 18LC|z_j-z_k|` (`norm_sub_le_of_mem_polySpace`); `L=0`: `f` is constant, so there is at most one point.
6. **`exists_hasLocalizedLagrange`**: `F_j = f_jJ_j` as in 2, with `|f_j| ≤ C` instead of `1`.
7. **`exists_le_count`.** Fix `ε<1` (otherwise trivial). Choose `η` with `(1-2η)^d ≥ 1-ε/4`, `k = [ηL]`, `N = L-2k`, `M = L-k = N+k`. Let `w` be Fekete points of degree `N`. By 2 (`ηL ≤ k+1`) they have localized Lagrange functions in `Π_M` at the scale `L`, as all their images by isometries (`IsFekete.comp_sphMap`); they are separated with constant 1 at the degree
   `N ≤ L`, so also at `L`. By 1, for all `u, r'`: `#(z∩B(u,r'+s/L)) ≥ #(Tw∩B(u,r')) ≥ π_Nσ̃(B(u,r'))` for the isometry `T` of `exists_le_card_mem_cap`. Given `r ≥ A/L` let `r' = r-s/L`. With `t` from `exists_normSurface_cap_le_mul` (`1/(1+η') ≥ 1-ε/4`) and `A ≥ s/t`, `r' ≥ (1-t)r`, so
   `σ̃(B_{r'}) ≥ (1-ε/4)σ̃(B_r)`. Take `L₀ ≥ 1`. For `L ≥ L₀`, `π_N/π_L ≥ (1-2η)^d(1-ε/4)` (`tendsto_dimPoly_div`, `N/L → 1-2η`). The product of the three factors is at least `1-ε`.
8. **`exists_count_le`.** Choose `η` with `(1+2η)^d ≤ 1+ε/4` (and `ε ≤ 1` without loss of generality), `k=[ηL]`, `N = L+2k`, `M = L+k = N-k`; `z` has localized functions in `Π_M`; `w` Fekete of degree `N`: by 3 they control `Π_M`, `N ≤ (1+2η)L ≤ K(k+1)`, `K = (1+2η)/η`, `k ≤ N`. By 1 and `exists_card_mem_cap_le`,
   `#(z∩B(u,r)) ≤ #(Tw∩B(u,r+s/L)) ≤ π_Nσ̃(B(u,r+s/L))`; `(1-t)(r+s/L) ≤ r` if `r ≥ A/L`, `A ≥ s/t`: `σ̃(B_{r+s/L}) ≤ (1+η')σ̃(B_r)`. And `π_N/π_L → (1+2η)^d`.
**Complete Lean proofs by referee rv2** (read-only, `scratch/` of the main folder): `card_le`, `mz_sampling`, `interp_sep` (`rv2_b.lean`), `le_count`, `interp_lagrange`, `cover`, `cover'` (`rv2_d.lean`), `count_le`, `lower_of_comp` (`rv2_f.lean`), `lower_iff` (`rv2_a.lean`), `conv_lower`, `cont_geo` (`rv2_e.lean`).

## Implementation notes
* Items 2 and 6 share one private lemma, `exists_hasLocalizedLagrange_of_bounded`.
* Item 5: by contradiction, with the infimum of `‖f‖` instead of that of `N(f)`; Nikolskii is applied
  before comparing the generations.
* Item 8: `K = 1/η + 2` and `(1+2η)^d < 1 + e/4` with `e = min ε 1`, so only two factors are needed.
* NOTEBOOK: the separation assumed in Theorem 3.2 of the paper is superfluous (items 4 and 5: the
  left MZ inequality replaces it, and interpolating arrays are always separated).

* Item 4: `∑_jJ(z_j)^p` is bounded with `exists_integral_peakPoly_inner_le` of M07 (`K = 1/η`), which
  gives `∫J ≤ C/π_L` directly.
* `tendsto_floor_mul_div` (`[tL]/L → t`) is a public lemma of this module, also used in M10.
