# Notebook: J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*

Pages are those of the printed version (Constr. Approx. 32 (2010), 513–521), the authoritative source.
The theorems are correct, with the obvious restriction `ε < 1` for the interpolating arrays.

## 1. Mistakes and gaps

1. **Definition of the upper density, p. 518.** `D⁺` is printed with a minimum over `z ∈ 𝕊^d`; it must be a maximum. With the minimum the interpolating part of Theorem 3.2 would be weaker, and the proof of Theorem 3.3 would not work.
2. **Proof of Theorem 3.3, p. 519: skipped degrees.** From `D⁻(𝒵_ε) ≥ 1` the paper deduces that `D⁻(𝒵) ≥ (1+ε)^{-d}`. But the degrees `[(1+ε)L]` skip some integers, and nothing is known about `𝒵` in those generations. (The words "unwind the definitions" also hide that the degree, the radius and `π_L` change from `𝒵_ε` to `𝒵`.) *Fix*: Theorem 2.1 holds, with the same proof, for every sequence of degrees `m(L)` with `L+[εL] ≤ m(L) ≤ K(L+1)`; use also `[(1+ε)L]+1`. For `0 < ε ≤ 1` the two sequences cover all the integers. For the interpolating arrays there is no problem: `[(1-ε)L]` takes all the values.
3. **Proof of Theorem 3.3, p. 519, and (4): "for all L".** The inequality `(1-ε)σ̃(B(z,α/L)) ≤ μ_L(B(z,α/L)) ≤ (1+ε)σ̃(B(z,α/L))` is stated for all `L`, but the definition of the densities gives it only for `L ≥ L(α)`. This is enough for Theorem 3.3. The statement is true for all `L ≥ 1` (`exists_count_bounds`), but it needs that `L₀` does not depend on `α`.
4. **Theorem 2.3, p. 518, and Corollary 3.4, p. 521,** need `ε < 1` for `𝒵_{-ε}`.
5. **Corollary 3.4, p. 521.** The arrays with densities `1 ± ε` are not `𝒵_{±ε}`, whose densities are `(1 ± ε)^d`, but `𝒵([tL])` with `t^d = 1 ± ε`.

## 2. Misprints and small imprecisions

- p. 515: "`A ≲ B` to denote `A ≲ CB`": it is `A ≤ CB`.
- p. 515, Definition 1.2: the interpolating arrays for `p = ∞` are not defined, although Theorem 2.3 includes `p = ∞`. We take the natural definition: bounded values and `‖Q_L‖_∞` bounded.
- p. 517: the auxiliary polynomial has `p(1) ≃ 1`, but the representation formula needs `p(1) = 1`. Normalize: `p = (P_n/P_n(1))²`.
- p. 518, first display: `z` is fixed and is also the variable of integration, and `j` is free. It must be `π_L ∫ |p(⟨z,w⟩)| dσ(w)`, and the step is the Plancherel–Pólya inequality with exponent 1 for `w ↦ p(⟨z,w⟩)`.
- p. 520: "for any large `z` and `L`": for any `z` and large `L`. The limit for the annuli needs the packing argument (`exists_empirical_annulus_le`).
- p. 520: the caps in the inequality of Molnár must have radius `η/(2L)` for a separation `η/L`, and the caps with centres near the boundary are not contained in the large cap. The inequality cannot hold for one cap (`1 > π/√12`), so `η ≤ κ` is true only in the limit `α → ∞`.
- p. 521: the infimum in the uniform estimate is over `i ≠ j`.
- p. 515: "when `d > 2`" in the quotation of [7, Theorem 1.7] should be `d > 1`, as in the arXiv version of [7].
- Small: p. 518, "upper and lower density, respectively" in the wrong order; caps are defined only for `R < 1`; `v_{L_{-ε}j}` lacks a comma; p. 514, `μ_L` with `x_j` instead of `z_{L,j}`; p. 516, "the" set of Fekete points is not unique; `L = 0` is excluded in `π_L ≃ L^d`, `π/(2L)`, `α/L`; p. 517, the degree of the polynomial is at most `[εL]`; p. 521, `ϵ` and `ε`.

## 3. Quoted results that are proved here

Plancherel–Pólya inequality for separated points; Reimer's separation `π/(2L)` (by the inequality of Bernstein and Szegő); Szegő's bounds for the Jacobi polynomials; the density theorem 3.2 of J. Marzo; Blümlinger's theorem (convergence on caps implies weak-* convergence); Fejes Tóth's bound for the minimal distance. The Riesz–Thorin theorem is in Tau Ceti.

## 4. Changes in the proofs and simplifications

1. **Theorem 3.2** has a short proof without concentration operators. If `w` has Lagrange functions in `Π_M` with fast decay at the scale `1/L`, and the values at `z` control the supremum norm of `Π_M`, then `#(w ∩ B(u,r)) ≤ #(z ∩ B(u,r+s/L))`: otherwise a nonzero combination of the Lagrange functions of the points of `w ∩ B(u,r)` vanishes on `z ∩ B(u,r+s/L)`, and this contradicts the decay at the point where the coefficient is largest. One of the two sets is a set of Fekete points of a slightly different degree, moved by an isometry so that the cap contains at least (at most) the average number of points.
2. **Theorem 3.3 without the perturbed arrays.** The same comparison applies directly to the Fekete points, and gives density one without Theorem 3.2.
3. **Theorems 2.1 and 2.3 without Riesz–Thorin.** Schur's test with the two bounds, for `q = 1` and `q = ∞`, gives inequality (2) for all `q`.
4. **Estimate (3)** is an identity: `∫ |P_L^{(d/2,d/2-1)}(⟨u,v⟩)|² dσ(u) = P_L(1)² σ(𝕊^d)/π_L`, because `(π_L/σ(𝕊^d)) P_L(⟨u,v⟩)/P_L(1)` is the reproducing kernel of `Π_L`. We follow the paper and use the bounds of Szegő. Any polynomial peak with fast decay can also replace `p`.
5. **The annuli** in the proof of Theorem 3.3 are not necessary: apply the convolution argument to the radii `r ± α/L` and use the continuity of `r ↦ σ̃(B(z,r))`.
6. **The local bound of the minimal distance in `𝕊²`** (p. 520–521) is obtained from the area of truncated Voronoi cells, instead of Molnár's inequality. The same lemma gives Fejes Tóth's bound.

7. **Theorem 3.2 does not need the hypothesis of separation.** For MZ arrays the left inequality of (1), applied to a polynomial peak, replaces it; `L^p`-interpolating arrays are always uniformly separated (`IsInterpolating.uniformlySeparated`; this is also stated in [7]). The Lean statements do not assume it.

## 5. Not formalized

Elliptic Fekete points, sections of line bundles, the remark on the roots of unity, the theorem [7, Theorem 1.7] quoted on p. 515, the numerical value of the limit of the minimal distance, and the exact inequality of Molnár.
