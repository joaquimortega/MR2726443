# M04 Fekete points and Lagrange polynomials
1. `card_eq`: a basis indexed by `Fin n` (`Module.finrank_eq_card_basis`). Change of basis: `b'_i = ∑_k A_{ik} b_k` with `A` invertible (`Basis.toMatrix`), so `(b'_i(x_j)) = A (b_k(x_j))`, `c = det A ≠ 0`. `isFekete_iff` follows.
2. **`exists_vandermonde_ne_zero`.** Suppose `Δ(x)=0` for all `x`. The evaluations `e_x : Π_L → ℂ` separate the points of `Π_L`, so they span the dual of `Π_L` (dimension `n`): if the span were proper, some `Q ≠ 0` would vanish at all `x`.
   So there are `n` independent evaluations, and their matrix in the basis `b` is invertible. (Lean: `Submodule.exists_fun_fin_finrank_span_eq`; or induction on the size of minors: choose `x_{k+1}` where the
   function `u ↦ det` of the minor of order `k+1` is not zero, it is a combination of `b_1..b_{k+1}` with coefficient of `b_{k+1}` equal to the minor of order `k`, different from 0.)
3. **Existence.** `x ↦ |Δ(x)|` is continuous on the compact nonempty space `Fin n → 𝕊^d` (`IsCompact.exists_isMaxOn`), with `b = Module.finBasis`. For the array, `card L = dimPoly d L → ∞` because `π_L ≥ c(L+1)^d`, `d ≥ 1`.
4. **Isometry.** `Q ↦ Q∘T` maps `Π_L` into itself (`exists_mem_polySpace_sphMap`) and is a bijection (inverse `T.symm`), so `b_i∘T` is a basis `b'` and `vandermonde b' x = vandermonde b (T∘x)`. `|Δ_b(T z)| = |Δ_{b'}(z)|` is maximal by
   `isFekete_iff` for `b'`: `|Δ_b(x)| = |Δ_{b'}(T⁻¹x)| ≤ |Δ_{b'}(z)|`.
5. **Lagrange functions.** Expand the determinant with the column `i` replaced (`Matrix.det_updateCol…`, `Matrix.cramer`): `Δ(z_1,…,u,…,z_n) = ∑_k b_k(u) · cofactor_{k}`, a combination of the `b_k`, so it is in `Π_L`. (`Function.update z i u` gives the
   matrix `updateCol i (fun k ↦ b_k(u))`.) `ℓ_i(z_j) = δ_{ij}`: for `j ≠ i` two columns are equal. Formula: `Q - ∑_jQ(z_j)ℓ_j ∈ Π_L` vanishes at all `z_j`; its coordinates `c` in `b` satisfy `c ᵥ* M = 0`, `det M ≠ 0`, so `c = 0`.
6. `|ℓ_i| ≤ 1`: the numerator is `|Δ|` at another choice of points, `isFekete_iff`. `|∑_jf(z_j)ℓ_j(u)| ≤ n‖f‖`. For a Fekete set `Δ(z) ≠ 0` by 2 (`IsFekete.vandermonde_ne_zero`).

## Implementation notes

* The determinant of the values of any `n` elements of `Π_L` is a constant multiple of `Δ`. This
  one fact gives the change of basis and the invariance by isometries.
* SIMPLIFICATION: in `IsFekete.comp_sphMap` no transported basis is built, and it is not needed
  that the constant `a` in `Δ(T x) = a Δ(x)` is different from `0`.
* In `exists_vandermonde_ne_zero` the points are found among the vectors `(b_i(u))_i` of `ℂⁿ`,
  which span `ℂⁿ`. The other statements use this theorem directly.
