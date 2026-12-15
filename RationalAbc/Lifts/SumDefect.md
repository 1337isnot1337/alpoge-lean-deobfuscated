# Sum Defect for the Lift Family

Companion guide to `RationalAbc/Lifts/SumDefect.lean` (MIT Project 11: `P.M54950`, `P.M55760`, `P.M40305`).

## Intuition: Why Two Full Slots and Many Half Slots?

Given a combination map `comb` acting on $k + 2$ points $a_v$ (with $k = \lceil t^7 \rceil$) in a Hadamard metric cone $X$, we want to upper-bound the **sum defect**
$$\sum_{v} \|a_v\| - \|\mathrm{comb}(a, \sigma)\|,$$
which measures how much cone norm is lost when combining the family. Each input $a_v$ lies within $r_0$ of a rescaled point $w_v \cdot y_v$, where $y_v$ approximates a reference point $q_{\mathrm{idx}(v)}$ of norm $\nu$ to within $e - 1$.

If every slot kept full weight $w_v = 1$, the triangle inequality would charge $O(e)$ to every slot, yielding a total loss of $O(k e)$—too large to absorb at scale $k \approx t^7$. Instead, the lift assigns **weight $1$ to the first two slots** and **weight $1/2$ to the remaining $k$ slots** (`slotWeight`, with total weight $2 + k/2$ by `sum_slotWeight`):

- **Full-weight slots ($v < 2$):** incur a linear loss of at most $2e$ each, contributing $4e$ in total.
- **Half-weight slots ($v \ge 2$):** scaling $y_v$ by $1/2$ pulls it halfway toward the cone apex. By the CAT(0) half-scale estimate (`dist_half_smul_le`), its distance to the test point $\gamma$ satisfies $d(\tfrac{1}{2} y_v, \gamma) \le \|\gamma\| - \tfrac{1}{2}\|y_v\| + e^2/\nu$. The radial term $\tfrac{1}{2}\|y_v\|$ cancels the slot's own norm identically, leaving only a **quadratic** transverse error $e^2/\nu$ per slot—so all $k$ samples together cost only $k e^2 / \nu$.

Passing the test family $\gamma$ and scale constants `lower`, `upper` as explicit parameters decouples this purely geometric Hadamard-cone estimate from the arithmetic construction of the test family.

## Anatomy of the Proof (`control_sum_defect`)

1. **Lower bound on the test radius $\mu$ (`P.M40305` L31–39).**
   From $t \ge 10^6$ we get $3/t \le 1$. Since $d(\gamma_\sigma, q_\sigma) \le 3/t$ and $\|q_\sigma\| = \nu \ge 10$, the cone triangle inequality (`coneNorm_le_add_dist`) forces $\mu = \|\gamma_\sigma\| \ge \nu - 3/t > 0$. Combined with $e \le \nu/5$, this also supplies the half-scale margin $\nu/2 + e \le \mu$.

2. **From polar pairing to a norm lower bound (`P.M40305` L40–44).**
   The test family provides a lower bound on $\langle \mathrm{comb}(a, \sigma), \gamma_\sigma \rangle$ carrying an outer factor of $\mu$. Chaining with cone Cauchy–Schwarz (`coneInner_le_mul_coneNorm`, proved in `P.M40305` L17–24 and factored into `MetricCone`) and cancelling $\mu > 0$ yields
   $$\|\mathrm{comb}(a, \sigma)\| \ge \sum_v \bigl(\mu - d(a_v, \gamma_{\mathrm{idx}(v)})\bigr) - \frac{\mathrm{lower}(\mathrm{upper} - \mathrm{lower})}{\nu - 1}.$$

3. **Per-slot defect control (`P.M40305` L45–66).**
   Subtracting the pairing sum from $\sum_v \|a_v\|$ isolates the local defect $\|a_v\| - \mu + d(a_v, \gamma_{\mathrm{idx}(v)})$ at each index $v$. Replacing $a_v$ by $w_v \cdot y_v$ via the triangle inequality costs $r_0$ in the norm and $r_0$ in the distance ($2 r_0$ per slot). Meanwhile, $d(y_v, \gamma_{\mathrm{idx}(v)}) \le e - 1 + 3/t \le e$.
   - For $v < 2$ ($w_v = 1$): $\|y_v\| - \mu \le \nu + (e - 1) - (\nu - 3/t) = e - 1 + 3/t$; adding $d(y_v, \gamma_{\mathrm{idx}(v)}) \le e - 1 + 3/t$ yields $2e - 2 + 6/t \le 2e$.
   - For $v \ge 2$ ($w_v = 1/2$): `dist_half_smul_le` yields $d(\tfrac{1}{2} y_v, \gamma_{\mathrm{idx}(v)}) \le \mu - \tfrac{1}{2}\|y_v\| + e^2/\nu$, so $\tfrac{1}{2}\|y_v\| - \mu + d(\tfrac{1}{2} y_v, \gamma_{\mathrm{idx}(v)}) \le e^2/\nu$.

4. **Summing and matching `sumDefectBound` (`P.M40305` L67–83).**
   Splitting off the first two indices via `Fin.sum_univ_succ` twice totals $2$ copies of $2e + 2r_0$ and $k = \mathrm{sampleCount}(t)$ copies of $e^2/\nu + 2r_0$. Recombining with the test-family penalty gives `sumDefectBound t lower upper ν e (2 * r₀)`:
   $$\sum_v \|a_v\| - \|\mathrm{comb}(a, \sigma)\| \le \frac{\mathrm{lower}(\mathrm{upper} - \mathrm{lower})}{\nu - 1} + 4e + \frac{k e^2}{\nu} + 2 r_0 (k + 2).$$

## Key Structural Takeaway

The entire proof is **black-box in `comb`**: it never inspects how the lifted point is formed, only that an external test family $\gamma$ witnesses a polar pairing lower bound. All of the heavy geometric savings come from trading $k$ linear triangle-inequality losses for $k$ quadratic CAT(0) half-scale losses.

## MIT Project 11 Source Map

| Lean declaration / step | MIT source | Lines | Role |
| --- | --- | --- | --- |
| `sampleCount`, `slotWeight`, `totalSlotWeight` | `P.M54950` | 21–23 | Sample count $\lceil t^7 \rceil$ and $\{1, 1, \tfrac{1}{2}, \dots, \tfrac{1}{2}\}$ weights |
| `sumDefectBound`, `stepDecay` | `P.M54950` | 24, 26–27 | Defect budget and $t^{-11/2}$ lift-step decay |
| `sum_slotWeight` | `P.M55760` | 10–13 | Weight normalization $\sum_{v < k+2} w_v = 2 + k/2$ |
| `coneNorm_le_add_dist`, `coneInner_le_mul_coneNorm` | `P.M40305` | 13–24 | Cone triangle & Cauchy–Schwarz (factored into `MetricCone`) |
| `control_sum_defect` (statement) | `P.M54950` | 55–58 | Abstract Hadamard-cone sum-defect inequality |
| `control_sum_defect` (proof) | `P.M40305` | 29–83 | Radius bound, pairing cancellation, full/half slot split |
