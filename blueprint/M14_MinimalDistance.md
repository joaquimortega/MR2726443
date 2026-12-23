# M14 The minimal distance
1. **κ**: `κ² = 16π/√12 = 8π/√3`; bounds with `Real.pi_gt_d6`, `Real.pi_lt_d6` and rational bounds of `√12`.
2. **Fejes Tóth.** `ω=ω_n∈(π/6,π/2]` for `n≥3`, `cot²ω = 1+2cos δ_n`, `δ_n=fejesTothBound n`, `cos δ_n = (cot²ω-1)/2 ∈ [-1/2,1)`, so `δ_n∈(0,2π/3]` and `1/sin²ω = 2+2cos δ_n = 4cos²(δ_n/2)`: `cos(δ_n/2)sin ω = 1/2`. Suppose `d(x_i,x_j) > δ_n` for all `i≠j`; let `δ` be the minimum of these distances, `δ>δ_n`.
   *If `δ_n<2π/3`* (`n ≥ 4`): choose `δ'∈(δ_n, min(δ,2π/3))`, `A,R` for `δ'` (M13.1). `cos(δ'/2)<cos(δ_n/2)`, so `sin(A/2)>sin ω` and `A>2ω`. By `card_mul_le` with `S=𝕊²`: `n·2π(1-π/(3A)) ≤ 4π`, that is `A(n-2) ≤ nπ/3`, `A ≤ 2ω`: contradiction. *`n=3`*: `δ_3=2π/3`: three points have a pair at distance ≤ `2π/3`:
   `|x_1+x_2+x_3|²≥0` gives a pair with `⟨x_i,x_j⟩ ≥ -1/2`.
3. **`dimPoly_two`**: `(2+2L)/2·C(1+L,L) = (L+1)²`.
4. **`mul_fejesTothBound_le`.** `n=(L+1)²≥4`, `n-2 ≥ L²` (`L ≥ 1`), `δ=δ_n`, `A=2ω_n = π/3+E/3`, `E=2π/(n-2)`: `(n/(n-2))π/3 = π/3+2π/(3(n-2))`. By `IsEquilateral.sq_le`, `E = 3A-π ≥ (√3/4)δ²`. Then `δ² ≤ (4/√3)·2π/(n-2) ≤ κ²/L²`. (`δ_n<2π/3` for `n≥4`, and `(δ_n,2ω_n)` satisfies the relations of `IsEquilateral`: `cos(δ_n/2) sin ω_n = 1/2`, as in 2.)
   **`mul_fejesTothBound_le_succ`.** `L²δ_L² = 2π·L²/(L²+2L-1)·(δ_L²/h(δ_L))`, `h(δ)=3A(δ)-π=2π/(n-2)`, `n-2=L²+2L-1`. The factor `L²/(L²+2L-1)` increases for `L≥1`. `h(δ)/δ²` increases in `δ`: `h(0)=0` and `h'(δ)/(2δ) = 3tan(δ/2)/(2δ(4cos²(δ/2)-1)^{1/2})` increases (`tan x/x` increases, the denominator decreases), so the monotone
   form of L'Hôpital's rule applies (`h(δ)/δ² = ∫_0^1 h'(sδ)/δ ds = ∫_0^1 s·[h'(sδ)/(sδ)]ds`). And `δ_L` decreases with `L`, because `ω_n` decreases, `cot` decreases and `arccos` decreases.
5. **Limit.** `cos δ_n = cos A/(1-cos A)`, `A=2ω_n=π/3+E/3`, so `1-cos δ_n = (1-2cos A)/(1-cos A)`. `(1-2cos A)/E → 1/√3` (derivative of `cos` at `π/3`), `1-cos A → 1/2`: `(1-cos δ_n)/E → 2/√3`. `δ_n → 0` (continuity of `arccos`), `(1-cos δ)/δ² → 1/2`. Hence `δ_n²/E → 4/√3`, `L²δ_n² = L²E·(δ_n²/E) → 2π·4/√3 = κ²`.
6. **Fekete, global**: `n=π_L=(L+1)²≥4`, 2 and 4.
7. **Fekete, local.** *Large `L`.* Let `δ=(κ+ε)/L`, small for large `L`, and suppose that the points of `𝒵(L)` in `B(z,α/L)` are at mutual distances `> δ` (as a finite set `V`; the points are different). `A,R` for `δ`, `R<δ`. `card_mul_le` with `S=B(z,α/L+δ)`: `#V·2π(1-π/(3A)) ≤ 2π(1-cos(α/L+δ))`. With `E=3A-π ≥ (√3/4)δ²`:
   `1-π/(3A) = E/(π+E) ≥ q/(π+q)`, `q=(√3/4)δ²`. By the lower density (`density_eq_one`, `le_lowerDensity_iff`) with `ε₁`: `#V ≥ (1-ε₁)(L+1)²σ̃(B(z,α/L)) = (1-ε₁)(L+1)²(1-cos(α/L))/2`. So `(1-ε₁)L²(1-cos(α/L))q ≤ 2(π+q)(1-cos(α/L+δ))`. Multiply by `L²` and let `L→∞` with `α` fixed: `1-cos x ~ x²/2`, `L²q=(√3/4)(κ+ε)²`:
   `(1-ε₁)α²(√3/4)(κ+ε)² ≤ 2π(α+κ+ε)²`. As `(√3/4)κ² = 2π`, this is `(1-ε₁)(1+ε/κ)² ≤ (1+(κ+ε)/α)²`, false for `ε₁` small and then `α` large (`α ≥ α₀(ε₁)`). So for this `α` there is `L₁` such that for `L ≥ L₁` every cap of radius `α/L` contains two such points.
   *All `L ≥ 1`.* Let `α' = max(α, 4L₁)`: for `L≥L₁` the cap of radius `α'/L` contains the one of radius `α/L`; for `1≤L<L₁` it is the whole sphere and 6 applies.

## Implementation notes
- `fejesToth`, `n = 3`, and `n ≥ 4` follow 2. The bound is stated through `cos δ_n = 1/(2 sin² ω_n) - 1` (`cot_formula`).
- 4, monotonicity: the integral form of L'Hôpital's rule is replaced by its differential form. With `φ(x) = 6 arcsin(1/(2 cos x)) - π` (`x = δ/2`) and `0 < a ≤ b < π/3`, `c = b/a`, the function `t ↦ φ(ct) - c²φ(t)` vanishes at `0` and increases
  on `[0, a]`, since `tan(ct) ≥ c tan t` and the denominator `(4cos² x - 1)^{1/2}` decreases. Hence `φ(b)/b² ≥ φ(a)/a²` (`sq_mul_triangleExcess_le`).
- 5: the two limits are combined as `L²(1 - cos δ_L) → κ²/2` (slope of `ω ↦ 2 - 1/(2 sin² ω)` at `π/6`, value `4√3`, and `L²(ω - π/6) → π/3`), and `1 - cos δ = sinc(δ/2)² δ²/2`. `δ_L → 0` follows from `δ_L ≤ κ/L`, not from continuity.
- 7: in the lower bound for `#V`, `(L+1)² ≥ L²` is used before the passage to the limit.
- 2, 4: `triangleExcess` and `hasDerivAt_triangleExcess` are those of M13; Here `φ = triangleExcess`. `arccos(-1/2) = 2π/3` is `Real.arccos_neg_one_half` of Tau Ceti.
- 7: the packing bound in a cap, `#V·q ≤ (1-cos(r+δ))(π+q)` for points of `B(z,r)` at mutual distances `≥ δ`, is `card_mul_le_of_subset_cap`; the choice of `α` is `exists_radius_eventually_lt`.

