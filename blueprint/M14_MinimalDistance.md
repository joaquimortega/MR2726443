# M14 The minimal distance
1. **κ**: `κ² = 16π/√12 = 8π/√3`; bounds with `Real.pi_gt_d6`, `Real.pi_lt_d6` and rational bounds of `√12`.
2. **Fejes Tóth.** `ω=ω_n∈(π/6,π/2]` for `n≥3`, `cot²ω = 1+2cos δ_n`, `δ_n=fejesTothBound n`, `cos δ_n = (cot²ω-1)/2 ∈ [-1/2,1)`, so `δ_n∈(0,2π/3]` and `1/sin²ω = 2+2cos δ_n = 4cos²(δ_n/2)`: `cos(δ_n/2)sin ω = 1/2`. Suppose `d(x_i,x_j) > δ_n` for all `i≠j`; let `δ` be the minimum of these distances, `δ>δ_n`.
   *If `δ_n<2π/3`* (`n ≥ 4`): choose `δ'∈(δ_n, min(δ,2π/3))`, `A,R` for `δ'` (M13.1). `cos(δ'/2)<cos(δ_n/2)`, so `sin(A/2)>sin ω` and `A>2ω`. By `card_mul_le` with `S=𝕊²`: `n·2π(1-π/(3A)) ≤ 4π`, that is `A(n-2) ≤ nπ/3`, `A ≤ 2ω`: contradiction. *`n=3`*: `δ_3=2π/3`: three points have a pair at distance ≤ `2π/3`:
   `|x_1+x_2+x_3|²≥0` gives a pair with `⟨x_i,x_j⟩ ≥ -1/2`.
3. **`dimPoly_two`**: `(2+2L)/2·C(1+L,L) = (L+1)²`.
4. **`mul_fejesTothBound_le`.** `n=(L+1)²≥4`, `n-2 ≥ L²` (`L ≥ 1`), `δ=δ_n`, `A=2ω_n = π/3+E/3`, `E=2π/(n-2)`: `(n/(n-2))π/3 = π/3+2π/(3(n-2))`. **Claim**: `E ≥ (√3/4)δ²`. Then `δ² ≤ (4/√3)·2π/(n-2) ≤ κ²/L²`. Proof of the claim: `cos δ = cos A/(1-cos A)` where `A∈(π/3,π)`; so with `h(δ)=3A(δ)-π`, `A(δ)=2arcsin(1/(2cos(δ/2)))`,
   `h(0)=0`, `h'(δ) = 3·2·(1-1/(4c²))^{-1/2}·sin(δ/2)/(4c²)`, `c=cos(δ/2)`: `h' = 3 sin(δ/2)/(c(4c²-1)^{1/2}) = 3tan(δ/2)/(4c²-1)^{1/2} ≥ 3(δ/2)/√3 = (√3/2)δ`, because `tan x ≥ x` and `4c²-1 ≤ 3`. Integrate from 0 to `δ<2π/3` (`n ≥ 4`; here `δ_n<2π/3`).
5. **Limit.** `δ_n→0`, and `h(δ)/δ² → √3/4` (from 4, `h'(δ)/δ → √3/2`; L'Hôpital, or the upper bound `h' ≤ (√3/2+ε)δ` near 0). `L²δ_n² = L²E/(h(δ_n)/δ_n²) → 2π·4/√3 = κ²`. `δ_n → 0` by continuity of `arccos`, `cot` at `π/6`.
6. **Fekete, global**: `n=π_L=(L+1)²≥4`, 2 and 4.
7. **Fekete, local.** *Large `L`.* Let `δ=(κ+ε)/L`, small for large `L`, and suppose that the points of `𝒵(L)` in `B(z,α/L)` are at mutual distances `> δ` (as a finite set `V`; the points are different). `A,R` for `δ`, `R<δ`. `card_mul_le` with `S=B(z,α/L+δ)`: `#V·2π(1-π/(3A)) ≤ 2π(1-cos(α/L+δ))`. With `E=3A-π ≥ (√3/4)δ²`:
   `1-π/(3A) = E/(π+E) ≥ q/(π+q)`, `q=(√3/4)δ²`. By the lower density (`density_eq_one`, `le_lowerDensity_iff`) with `ε₁`: `#V ≥ (1-ε₁)(L+1)²σ̃(B(z,α/L)) = (1-ε₁)(L+1)²(1-cos(α/L))/2`. So `(1-ε₁)L²(1-cos(α/L))q ≤ 2(π+q)(1-cos(α/L+δ))`. Multiply by `L²` and let `L→∞` with `α` fixed: `1-cos x ~ x²/2`, `L²q=(√3/4)(κ+ε)²`:
   `(1-ε₁)α²(√3/4)(κ+ε)² ≤ 2π(α+κ+ε)²`. As `(√3/4)κ² = 2π`, this is `(1-ε₁)(1+ε/κ)² ≤ (1+(κ+ε)/α)²`, false for `ε₁` small and then `α` large (`α ≥ α₀(ε₁)`). So for this `α` there is `L₁` such that for `L ≥ L₁` every cap of radius `α/L` contains two such points.
   *All `L ≥ 1`.* Let `α' = max(α, 4L₁)`: for `L≥L₁` the cap of radius `α'/L` contains the one of radius `α/L`; for `1≤L<L₁` it is the whole sphere and 6 applies.
