# Scale Parameters for the Lift Family

This companion note explains the real-analysis parameter bounds in
`RationalAbc/Lifts/ScaleParameters.lean`, distilled from MIT Project 11
(`P.M74233`, `P.M19989`, `P.M54950`). All estimates are pure elementary
inequalities on real numbers and natural-number counts; they decouple the
bookkeeping of the size induction up to `2J` from any geometric or cone
machinery.

## 1. The Three-Scale Hierarchy

The lift induction tracks three ordered scales satisfying
`10^6 ≤ t ≤ lam ≤ J` together with a prime `p ≥ J^10`:

- **`t` (error scale):** controls per-step decay (`t⁻⁵ / √t`) and width (`t⁻²`).
- **`lam` (summand budget):** upper-bounds the number of lifted summands.
- **`J` (size horizon):** sets the induction ceiling `2J` and quadratic budget `J² / 2`.

Crucially, order alone (`10^6 ≤ t ≤ lam ≤ J`) never implies polynomial
separation. Two independent power hypotheses supply the gaps:
`t^a ≤ lam` with `a ≥ 20` (yielding `t^20 ≤ lam`) and `lam^21 ≤ J`
(yielding `2 lam ≤ J`).

## 2. Why the Three Blocks of Bounds Work

### Step Decay (`P.M54950` ll. 29–31, 98–102; `P.M19989` ll. 11–19, 67–78)
For `t ≥ 1`, `1 ≤ √t ≤ t` sandwiches the half-integer step factor between
two adjacent integer powers:
`t⁻⁶ ≤ t⁻⁵ / √t ≤ t⁻⁵.`
The lower bound `t⁻⁶` lets the induction absorb auxiliary `8δ ≤ t⁻⁶` errors
and higher-order residuals `3 t⁻⁸ = (3 t⁻²) t⁻⁶ ≤ t⁻⁶` (once `t ≥ 16`), so
the leading coefficient `3` grows to at most `4`. Meanwhile, `t ≥ 16` forces
the upper bound `t⁻⁵ ≤ 1 / 16`, keeping every step strictly contractive.

### Prime & Width Separation (`P.M74233` ll. 8–24; `P.M54950` ll. 33–38, 110–117)
Once `J ≥ 2`, `2J ≤ J^10 ≤ p` guarantees that every intermediate size up to
`2J` stays safely below the prime modulus `p` (and `p ≥ 7`). At `t ≥ 10^6`,
the inverse-square scale `t⁻²` is tiny enough to keep width denominators
strictly bounded away from zero (`t⁻² < 1/4`, and even `(t⁻²)² < 1/4`).
Monotonicity of `a ↦ t^a` on `t ≥ 1` then reduces any `t^a ≤ lam` (`a ≥ 20`)
to the fixed threshold `t^20 ≤ lam`.

### Summand Counts & Normalization (`P.M54950` ll. 24–26, 43–61, 98–108, 137–151)
A lifted family consists of `2` full-weight terms and `k = ⌈t^7⌉` half-weight
terms, giving `k + 2` summands and total weight `W = 2 + k / 2`:

- **Count vs. budget:** `⌈t^7⌉ + 2 < t^7 + 3 ≤ t^8 ≤ t^20 ≤ lam` (`t ≥ 4`).
- **Uniform error inflation:** `1 ≤ (k + 2) / (2 + k / 2) ≤ 2`, so normalizing
  at most doubles per-summand error.
- **Singleton errors:** `W ≥ t^7 / 2` gives `W⁻¹ ≤ 2 t⁻⁷`, and `⌈lam⌉ ≥ lam`
  ensures `(3 lam / t) / ⌈lam⌉ ≤ 3 / t`.
- **Defect & quadratic headroom:** `√t ≥ 1000` caps `1 + 3 / √t ≤ 1.003`, and
  `2 lam ≤ J` (from `lam^21 ≤ J`) puts both `lam · J` and `J` inside `J² / 2`.

## 3. MIT Project 11 Source Map

| Section | Lean Theorems | MIT Project 11 Sources |
| :--- | :--- | :--- |
| Step decay | `stepDecay_bounds`, `inverse_fifth_le_one_div_sixteen`, `stepDecay_error_bounds`, `stepDecay_residual_bound` | `P.M54950` ll. 29–31, 98–102; `P.M19989` ll. 11–19, 67–78 |
| Prime & width | `two_mul_le_tenth_pow`, `scale_width_bounds`, `prime_scale_bounds` | `P.M74233` ll. 8–24; `P.M54950` ll. 33–38, 110–117 |
| Ratios & counts | `scale_count_le_lam`, `scale_count_ratio_bounds`, `scale_inverse_weight_le`, `scale_ceiling_error_le`, `scale_sqrt_ratio_bounds`, `scale_ratio_bounds`, `scale_ratio_bounds_of_pow` | `P.M54950` ll. 24–26, 43–61, 98–108, 137–151; `P.M19989` ll. 38–55, 75–88 |
