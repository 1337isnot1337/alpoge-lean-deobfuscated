# Why Tail Distance Works in Metric-Cone Lifts

## Core Mechanism: Orthogonal Algebraic Collapse and Metric Perturbation

In the rational $abc$ metric-cone framework, a multi-point lift
$\operatorname{comb}(z)$ aggregates $k + 2$ cone points indexed by distinct
labels $c : \operatorname{Fin}(k+2) \to \iota$. The theorem `tail_distance`
bounds the error when approximating $\operatorname{comb}(z)$ by the binary
Hadamard box sum $z_0 \boxplus_2 z_1$, assuming every tail entry
$z_v$ ($v \ge 2$) satisfies $\operatorname{coneNorm}(z_v) = d(z_v, 0) \le r$.

Comparing $\operatorname{comb}(z)$ directly to $z_0 \boxplus_2 z_1$ mixes
two different arities. The proof decouples algebra from geometry by inserting
the hard tail truncation $z' = \operatorname{truncateTail}(z)$ (`P.M87242`,
line 52), which preserves $z_0, z_1$ and zeroes every coordinate $v \ge 2$:

1. **Exact algebraic collapse on zero tails (`comb_eq_box_of_tail_zero`).**
   Because $c$ is injective, extending $z$ by zero outside $\operatorname{im}(c)$
   (`labelledFamily`) recovers each coordinate at its label
   (`labelledFamily_apply`, `P.M87242` lines 18–22) and guarantees $c_0 \neq c_1$
   (`P.M87242` lines 23–25). On a zero tail, every label in
   $\operatorname{im}(c) \setminus \{c_0, c_1\}$ evaluates to $0$
   (`labelledFamily_support_subset_pair`, `P.M87242` lines 30–43).
   Finite-support invariance (`hrestrict` / `w144377`, line 27) prunes all $k$
   zero entries, and the two-point law (`hpair` / `w357515`, line 29)
   evaluates the remaining pair to $z_0 \boxplus_2 z_1$. Hence
   $\operatorname{comb}(z') = z_0 \boxplus_2 z_1$ with zero error.

2. **Exact $\ell^1$ radial accounting (`sum_dist_truncateTail`, `tail_distance`).**
   Rewriting $z_0 \boxplus_2 z_1$ as $\operatorname{comb}(z')$ places both
   terms inside $\operatorname{comb}$, unlocking the $1$-Lipschitz product
   estimate (`hlip` / `w511303`, line 57):
   $d(\operatorname{comb}(z), \operatorname{comb}(z')) \le \sum_v d(z_v, z'_v)$.
   Peeling off $v = 0, 1$ via `Fin.sum_univ_succ` twice (`P.M87242` line 58)
   kills the head terms ($d(z_0, z_0) = d(z_1, z_1) = 0$), while for each tail
   index $v = i + 2$, $z'_v = 0$ converts $d(z_v, z'_v)$ into
   $\operatorname{coneNorm}(z_v) \le r$. Summing $k$ bounds yields $k \cdot r$
   (`P.M87242` lines 59–66), covering $k = 0$ without needing $0 \le r$
   because the empty sum is $0 = 0 \cdot r$.

## Separating Arithmetic Labels from Cone Geometry

In `P.M87242`, the ambient signature lives over `AlgebraicClosure (ZMod p)` and `OnePoint K`,
and uses characteristic-$p$ label injectivity (`v645675.w224038`, line 51). Once distinctness of
the $k + 2$ labels is established, the arithmetic disappears and the proof becomes pure metric-cone
perturbation theory driven solely by finite-support restriction (`hrestrict`), pair evaluation
(`hpair`), and coordinate-wise $1$-Lipschitzness (`hlip`).

## Exact MIT Source Citations

- `P.M87242` lines 12–43 (`w324775`): `labelledFamily` & `labelledFamily_apply`
  (lines 18–22), `c 0 ≠ c 1` (lines 23–25), `w144377` & `w357515` (lines 26–29),
  and zero-tail support inclusion (lines 30–43).
- `P.M87242` lines 48–66 (`w164158`): injectivity `v645675.w224038` (line 51),
  `truncateTail` (line 52), zero-tail collapse (lines 53–55), `w511303` (line 57),
  and `Fin.sum_univ_succ` tail sum (lines 58–66).
- `P.M54950` lines 60–61, 72–75: upstream `w895311` statement and lift interface.
