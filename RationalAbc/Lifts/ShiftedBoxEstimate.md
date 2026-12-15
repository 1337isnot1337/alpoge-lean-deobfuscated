# Shifted Box Estimate

Companion guide to `RationalAbc/Lifts/ShiftedBoxEstimate.lean` (MIT Project 11, `P.M17545`, lines 10–226).

## Mathematical Overview

To compare a lifted box sum against its shifted version across $n$ rapidly decreasing scales $q_0 > q_1 > \dots > q_n$, the proof separates four independent ingredients:

1. **Finite Hadamard cone sums (`coneSum`, `dist_coneSum_le`, `map_coneSum`, `P.M17545` L10–18, 75–80).**
   Folding the binary box sum `⊞₂` along `Finset.toList` requires no associativity hypothesis. Induction on the list length turns the binary nonexpansive bound $d(a \boxplus_2 b, c \boxplus_2 d) \le d(a, c) + d(b, d)$ (`ConeAlgebra.dist_box_le`) into the coordinate-wise sum inequality
   $$d\Bigl(\bigoplus_{a \in s} x_a,\; \bigoplus_{a \in s} y_a\Bigr) \le \sum_{a \in s} d(x_a, y_a),$$
   and any map preserving `0` and `⊞₂` commutes with `coneSum`.

2. **Surjective shifted projections on `Fin (n + 1) → ZMod N` (`shiftedProjectionHom`, `uniform_shiftedProjection`, `P.M17545` L19–42).**
   For each coordinate $i < n$ and integer weight $v$, the group homomorphism $(x_0, \dots, x_n) \mapsto x_i + v x_{i+1}$ is surjective onto `ZMod N`: setting coordinate $i$ to $y$ and every other coordinate to $0$ yields an explicit preimage. Pushing a uniform product variable through a surjective homomorphism preserves uniformity and retains independence from any ambient variable $Z$.

3. **Rapid scale separation (`scale_strictAnti`, `shift_ratio_le`, `inverse_cube_error_le_half`, `P.M17545` L43–70).**
   When consecutive scales satisfy $q_{i+1} J^{45} \le q_i$ with $J > 1$, the sequence $q$ is strictly decreasing—so distinct indices produce distinct scale names—and the ratio of any shifted residue tail to $q_i$ shrinks rapidly. At $J \ge 16$, the combined cubic-inverse error stays below $1/2$, forcing the per-coordinate distance bound `coordinate_dist_le_half`.

4. **Wrap-event localization and shifted-box distance (`shiftedProjection_ne_implies_wrap`, `sample_shift_le`, `shifted_box_estimate`, `P.M17545` L57–226).**
   Outside the coordinate where a shifted modular addition wraps around `ZMod (q a)`, the shifted projection agrees identically (`shiftedProjection_addResidues_of_ne`). Controlling the wrap probability across all $n$ coordinates via `sample_shift_le` and summing via `dist_coneSum_le` bounds the distance between the lifted sum (`liftedSum`) and the target box sum.

## MIT Project 11 Source Map

| Lean declaration | MIT source | Lines | Role |
| --- | --- | --- | --- |
| `coneSum`, `dist_coneSum_le` | `P.M17545` | 10–18 | Finite `⊞₂` fold and coordinate-wise triangle bound |
| `uniform_coordinate`, `shiftedProjectionHom_surjective` | `P.M17545` | 19–42 | Surjective adjacent-coordinate linear maps on `ZMod N` |
| `scale_strictAnti`, `shift_ratio_le` | `P.M17545` | 43–56 | Geometric separation $q_{i+1} J^{45} \le q_i$ |
| `shiftedProjection_ne_implies_wrap`, `sample_shift_le` | `P.M17545` | 57–140 | Wrap-event bound on shifted residue additions |
| `liftedSum`, `dist_liftedSum_box_le`, `shifted_box_estimate` | `P.M17545` | 141–226 | Equivariant lifted sum and shifted-box distance bound |
