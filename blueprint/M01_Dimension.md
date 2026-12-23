# M01 Dimension
`E_L` is `restrictTotalDegree (Fin (d+1)) ℂ L`.
1. **Finite dimension.** `polySpace d L` is the image of `E_L`, finite dimensional (search `restrictTotalDegree` finite, or: it is spanned by finitely many monomials; `Module.Finite.map`).
   `dimPoly_zero`: `Π_0` is the line of the constants (`exists_eq_const_of_mem_polySpace_zero`). `dimPoly_pos`: `1 ∈ Π_L`, `1 ≠ 0`. `dimPoly_mono`: `Submodule.finrank_mono` and `polySpace_mono`.
2. **`finrank_harmonicSpace`.** The restriction to the sphere is injective on homogeneous polynomials: if `q` is homogeneous of degree `ℓ` and `evalSph d q = 0`, then for `x ≠ 0` real `q(x) = |x|^ℓ q(x/|x|) = 0`, and `q(0) = 0`
   too, by continuity or because `q(0)=0` for `ℓ>0` and `q` is constant for `ℓ=0`. So `q` vanishes on `ℝ^{d+1}`; a complex polynomial that vanishes on an infinite product set is zero (`MvPolynomial.funext_set` or
   `MvPolynomial.funext` applied after the map; real and imaginary parts of the coefficients also work). With `harmonicSpace_eq_map`, `(Submodule.equivMapOfInjective f hf p).finrank_eq`.
   *Shorter*: Tau Ceti has it. `evalSph d = MvPolynomial.sphereEval` (`MvPolynomial.algHom_ext`), `harmonicSpace d l = LinearMap.range (harmonicSphereRestriction (Fin (d+1)) l)`, and `MvPolynomial.finrank_range_harmonicSphereRestriction` (`TauCeti.Analysis.MvPolynomial.Sphere`).
3. **`dimPoly_eq_sum`.** `Π_L = ⨆_{ℓ≤L} ℋ_ℓ` (`polySpace_eq_iSup`), and the sum is direct: if `∑_ℓ evalSph q_ℓ = 0` with `q_ℓ` harmonic of degree `ℓ`, multiply by `conj(q_m)` and integrate. `conj` of a harmonic homogeneous polynomial
   is one (map the coefficients by `starRingEnd`), and by `integral_mul_eq_zero` only `∫|q_m|²dσ` remains, so `q_m = 0` on the sphere (continuous, `σ` is positive on open sets: `surface_cap_ne_zero`). Lean: by induction on `L` (`Nat.iSup_le_succ`) with `Submodule.finrank_sup_add_finrank_inf_eq` and `Π_L ⊓ ℋ_{L+1} = ⊥`: `Q` in both has `∫ Q conj Q = 0` because `conj Q ∈ ℋ_{L+1}` and `Q ∈ ⨆_{ℓ≤L}ℋ_ℓ`.
4. **`dimPoly_eq`.** *Shortest*: `MvPolynomial.finrank_harmonicSubmodule_mul` for `Fin (d+2)` gives `π_L·d!L! = (2L+d)(L+d-1)!`, which is the formula. Or: By 2, 3 and Tau Ceti `MvPolynomial.finrank_harmonicSubmodule_succ` (with `m = d+1`), `π_L = ∑_{k≤L} dim H_k(d+1) = dim H_L(d+2)`, and `finrank_harmonicSubmodule_eq_choose_sub`,
   `finrank_harmonicSubmodule_succ_eq_multichoose_add` or `finrank_harmonicSubmodule_mul` give the binomials: `π_L = C(d+L,d) + C(d+L-1,d)` (second term `0` for `L=0`), and
   `C(d+L,L) = (d+L)/d · C(d+L-1,L)`, `C(d+L-1,d) = L/d · C(d+L-1,L)`; the sum is `(d+2L)/d · C(d+L-1,L)`.
5. **Bounds.** With `d = e+1`: `C(e+L, L) = C(e+L,e) = (L+1)(L+2)…(L+e)/e!` (`Nat.ascFactorial`), so it lies between `(L+1)^e/e!` and `(e+1)^e (L+1)^e/e!`, and `(d+2L)/d` lies between `(L+1)/d` and `(2/d + 1)(L+1)`.
6. **Limits.** `(L+i)/L → 1` for each `i ≤ e`, so `C(e+L,L)/L^e → 1/e!`, `(d+2L)/(dL) → 2/d`; the product is `2/(d·e!) = 2/d!`. `tendsto_dimPoly_div`: `π_{m}/π_L = (π_m/m^d)·(m/L)^d·(L^d/π_L)`, `m(L)→∞` because `m/L→t>0`.

## Implementation notes

* SIMPLIFICATION: `finrank_harmonicSpace` is proved by the shorter route of step 2
  (`MvPolynomial.finrank_range_harmonicSphereRestriction` of Tau Ceti), and `dimPoly_eq` by the
  shortest route of step 4 (`MvPolynomial.finrank_harmonicSubmodule_mul`, the factorial formula),
  not as a sum of binomial coefficients.
* NOTEBOOK: p. 513 has `π_L ≃ L^d`; this needs `L ≥ 1`. With `L = 0` allowed, as in
  `exists_dimPoly_bounds`, the comparison is with `(L + 1)^d`.
* `integrable_surface` (a continuous function on `𝕊^d` is integrable) is public, for the later
  modules.
