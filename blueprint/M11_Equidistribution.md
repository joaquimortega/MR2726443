# M11 Theorem 3.3
1. `μ_L` has mass `m_L/π_L = 1`; `μ_L(B) = count/π_L`; integrals of Dirac measures (`integral_finsetSum_measure`, `integral_smul_measure`, `integral_dirac`).
2. **Convolution argument.** Let `s = σ̃(B(v,ρ)) > 0`, independent of `v`. By Fubini on `𝕊^d×𝕊^d` for the indicator of `{(v,w) | d(v,w)<ρ, v∈B(z,r)}` (open set, bounded function, finite measures):
   `∫_{B(z,r)}μ(B(v,ρ))dσ̃(v) = ∫σ̃(B(z,r)∩B(w,ρ))dμ(w) ≤ s μ(B(z,r+ρ))`, because the intersection is empty unless `d(z,w) < r+ρ`. The left side is at least `a s σ̃(B(z,r))`. Divide by `s`.
   Upper bound: `s μ(B(z,r)) = ∫_{B(z,r)}σ̃(B(w,ρ))dμ(w) = ∫∫1_{d(v,w)<ρ, w∈B(z,r)} ≤ ∫_{B(z,r+ρ)}μ(B(v,ρ))dσ̃(v) ≤ a s σ̃(B(z,r+ρ))`. This is the convolution of (4) with `χ_{B(N,r)}/σ̃(B(N,α/L))` in the paper, without the group `SO(d+1)`.
3. **Annuli.** The points of `𝒵(L)` in `D = B(z,r+ρ)∖B(z,r-ρ)` are centres of disjoint caps of radius `h = ε₀/(2(L+1))`, contained in `D' = B(z,r+ρ+h)∖B(z,r-ρ-h)`. So their number is at most `σ̃(D')/σ̃(B(h)) ≤ C(L+1)^dσ̃(D') ≤ C'π_Lσ̃(D')`. For `L` large `h ≤ ρ`, `σ̃(D') ≤ σ̃(B(r+2ρ))-σ̃(B(r-2ρ))`,
   small for small `ρ` by the continuity of the measure of caps at `r` (M02).
4. **Caps.** Fix `ε`. By `density_eq_one` and M10.1 there is `α` with `(1-ε)σ̃(B(v,α/L)) ≤ μ_L(B(v,α/L)) ≤ (1+ε)σ̃(B(v,α/L))` for all `v` and large `L`. By 2 with `ρ_L=α/L`: `(1-ε)σ̃(B(z,r-ρ_L)) ≤ (1-ε)σ̃(B(z,r)) ≤ μ_L(B(z,r+ρ_L))` and `μ_L(B(z,r-ρ_L)) ≤ (1+ε)σ̃(B(z,r)) ≤ (1+ε)σ̃(B(z,r+ρ_L))`.
   By 3, `μ_L(B(z,r+ρ_L)) - μ_L(B(z,r-ρ_L)) ≤ ε` for large `L`. So `|μ_L(B(z,r)) - σ̃(B(z,r))| ≤ 3ε`.
5. **Blümlinger.** `f` continuous, `ε>0`; by uniform continuity there is `r` with `|f(u)-f(v)| ≤ ε` if `d(u,v)<r` (chordal distance ≤ geodesic). `f_r(u) = s⁻¹∫_{B(u,r)}f dσ̃`, `s=σ̃(B(r))`; `|f_r-f| ≤ ε`. By Fubini `∫f_rdμ_L = s⁻¹∫f(v)μ_L(B(v,r))dσ̃(v) → s⁻¹∫f(v)s dσ̃(v) = ∫f dσ̃` by dominated convergence
   (bounded by `‖f‖`, `μ_L(B(v,r)) ≤ 1`, measurable in `v`). So `limsup|∫fdμ_L-∫fdσ̃| ≤ ε`.
6. Theorem 3.3 is 4 and 5. The second form: `integral_empirical` and `normSurface = σ(𝕊^d)⁻¹•σ`.

## Implementation notes
- Step 2 is Fubini on `𝕊^d × 𝕊^d` for an open set, without the group `SO(d+1)`.
- Step 4 takes `ε/2` in the density inequalities; the total error is `ε`. SIMPLIFICATION: `IsFeketeArray.exists_count_bounds` can replace `density_eq_one`; then Theorem 3.3 does not use Theorems 2.1, 2.3 and 3.2.
- SIMPLIFICATION (not formalized): step 3 also follows from the argument of `cap_le_mul_of_forall_cap`, extended to general sets, and `μ_L(B(v,h)) ≤ 1/π_L`. The packing of disjoint caps of the written proof is what is formalized.
- NOTEBOOK (p. 520): `μ_L(B(z,r+α/L) ∖ B(z,r-α/L)) → 0` needs, besides the uniform separation, that the measure of the annulus tends to `0` (continuity of the measure of a cap in its radius).
- NOTEBOOK (p. 520): "for any large `z` and `L`" means "for any `z` and large `L`".
- The two convolution bounds hold for every finite measure `μ` on `𝕊^d`, not only for probability measures.
- Step 3 uses the private lemma `sum_cap_le_annulus`, and the Fubini identity of step 5 is the private lemma
  `integral_setIntegral_cap`.
