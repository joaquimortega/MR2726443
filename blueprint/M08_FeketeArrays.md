# M08 Theorems 2.1 and 2.3
**`isMZ_comp`** (proof of Theorem 2.1). `N = m(L)`, points `z = 𝒵(N)`, `n = π_N ≥ π_L` since `m(L) ≥ L`. `k = N-L ≥ [εL]`, so `k+1 ≥ εL`, `k ≤ N`, `L+k = N`; `N ≤ K(L+1) ≤ K'(k+1)` with `K' = |K|(1/ε+1)`. `π_L ≤ π_N ≤ C π_L` by the bounds of M01.
- *Left inequality*: the points are separated at the degree `N` with constant `1`, so (`IsSepAt.mono_degree`) at the degree `L` with a constant `1/(|K|+1)` (`N+1 ≤ (|K|+1)(L+1)`); Plancherel–Pólya at the degree `L` (M03).
- *Right inequality*: `Q = Q[(Q(z_j))]` (`eq_weightedSum`, with `M = L`) and inequality (2) for the exponent `p.toReal ≥ 1`, or `exists_norm_weightedSum_le` for `p = ∞`. Take the maximum of the constants.
**Theorem 2.1**: `[(1+ε)L] = L+[εL]` (`Nat.floor_add_natCast`…), `≤ (1+ε)(L+1)`. Unfold `perturb`.
**Theorem 2.3**: `N = [(1-ε)L]`, `k = min(L-N, N)`; `N+k ≤ L`, `k ≤ N`; if `k = L-N` then `k+1 ≥ εL ≥ εN`, otherwise `N = k`: `N ≤ (1/ε+1)(k+1)`. `Q_L = Q[c_L] ∈ Π_{N+k} ⊆ Π_L`, `Q_L(z_j)=c_{L,j}`; by (2)
`∫|Q_L|^p ≤ C/π_N ∑|c_{L,j}|^p ≤ C'/π_L∑|c_{L,j}|^p`, because `L+1 ≤ (N+1)/(1-ε)+1 ≤ C(N+1)` gives `π_L ≤ Cπ_N`. `π_N ≤ π_L` by monotonicity.
**`UniformlySeparated.comp`**: `ε/(m(L)+1) ≥ ε/((|K|+1)(L+1))`.

## Implementation notes
- In `isMZ_comp` the bound `π_N ≤ Cπ_L` is not needed: `π_L ≤ π_N` gives the right inequality, and the left one uses Plancherel–Pólya at the degree `L`.
- `IsFeketeArray.isMZ_comp` is the general-degree form of Theorem 2.1; `theorem2_1` is a consequence.
- In Theorem 2.3 the inequality `N ≤ (1/ε+1)(k+1)` and the bound `π_L ≤ Mπ_N` are private lemmas.
