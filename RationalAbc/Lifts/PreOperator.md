# Base-p Digit Splitting and the Pre-Shift Operator

## Why the Mathematics Works

Every `(j + 1)`-digit base-`p` residue in `ZMod (p ^ (j + 1))` splits uniquely into its least
significant digit (`lowDigit`, reduction modulo `p`) and its `j`-digit right-shifted tail
(`highDigits`, quotient by `p`). Because `a.val + p * b.val < p ^ (j + 1)` whenever `a < p`
and `b < p ^ j` (`joined_lt`), the maps `(lowDigit, highDigits)` and `joinDigits` form an
explicit bijection `digitEquiv p j : ZMod (p ^ (j + 1)) ≃ ZMod p × ZMod (p ^ j)` requiring
only `[NeZero p]`—primality of `p` never enters base-`p` radix arithmetic.

This finite equivalence drives the entire probabilistic and metric-cone recursion in `DigitSplitModel`:

- **Uniformity to independence (`uniform_digits`, `uniform_digit_pairs`):** Pushing a uniform
  map `L : Ω → ZMod (p ^ (j + 1))` through `digitEquiv p j` yields a uniform pair on
  `ZMod p × ZMod (p ^ j)`. Since product uniformity gives uniform, independent coordinates
  (`uniform_prod`), the low digit `lowDigit ∘ L` and tail `highDigits ∘ L` are automatically
  uniform and independent. Applying `digitPairEquiv` separates jointly uniform pairs `(L, L')`
  into independent low-digit and tail pairs by the exact same mechanism.
- **Orthogonal cone splitting (`scaled_ref_digits`, `ref_digits`):** In the Hadamard metric
  cone `X`, the reference map `M.ref` is invariant under codomain equivalences (`ref_equiv`)
  and converts independent pairs into the `L²` box sum `⊞₂` (`ref_split`). Composing both
  with `digitEquiv` gives `c • M.ref L = c • M.ref (lowDigit ∘ L) ⊞₂ c • M.ref (highDigits ∘ L)`.
- **Fixed point and diagonal induction (`preShift_ref`, `diagonal_identity`):** Defining
  `preShift M c x L := c • M.ref (lowDigit ∘ L) ⊞₂ x (highDigits ∘ L)` makes `c • M.ref` an
  exact fixed point of `preShift M c` on uniform inputs. Iterating `preShift M 1` from `0`
  defines `diagonal M p j`. At `j = 0`, `ZMod (p ^ 0)` is a `Subsingleton` via
  `ZMod.subsingleton_iff.2 (pow_zero p)`, forcing `M.ref E = 0` (`ref_zero`); each step
  `j → j + 1` peels off one independent digit and reconstructs `M.ref E` inductively.

## Why Truncation Commutes with `preShift`

From `ZMod (p ^ (j + 2))` to `ZMod (p ^ (j + 1))`, `highDigits` drops the *least* significant
digit while `projMod` drops the *most* significant digit (reduction modulo `p ^ (j + 1)`).
The Euclidean identity `n % (p * m) = n % p + p * (n / p % m)` (`mod_digit_decomposition`,
with `m = p ^ j`) proves that cutting off the top digit leaves the bottom digit intact
(`lowDigit_projMod`) and commutes with stripping the bottom digit (`highDigits_projMod`).
Because `liftLevel x L = x (projMod ∘ L)` acts solely on the codomain of `L`, `liftLevel`
commutes with `preShift M c` (`liftLevel_preShift`) at every scale `c : ℝ≥0`, completely
independent of the probability space or metric-cone geometry.

## Unifying the Four Source Modules

Four Project 11 modules (`P.M02440`, `P.M93734`, `P.M98555`, and `P.M76008`) share the same base-`p`
digit-splitting machinery for the `pre` shift operator. `PreOperator.lean` factors that common
structure into three layers—pure `ZMod` radix arithmetic (`Digits`), a 5-axiom interface
(`DigitSplitModel`), and the shared operator calculus (`Operators`)—requiring only `[NeZero p]`
rather than `[Fact p.Prime]`.

## Exact MIT Citations

- **`P.M02440` (verified verbatim):** Lines 11–13 (`w246462` → `uniform_digits`); lines 15–18
  (`w598445` → `ref_digits`); lines 20–28 (`w865845`, including `ZMod.subsingleton_iff.2 (pow_zero p)`
  at line 23) & lines 30–32 (`w010753` → `diagonal` and `diagonal_identity`).
- **`P.M93734` (cited in module):** Lines 17–19 (`lowDigit`, `digitEquiv`, `uniform_digits`);
  lines 21–27 (scaled `preShift`); lines 33–40 (`scaled_ref_digits`, `preShift_ref`).
- **`P.M98555` (cited in module):** Lines 12–13 (`liftLevel`); lines 15–21 (`projMod`,
  `mod_digit_decomposition`, `lowDigit_projMod`, `highDigits_projMod`, `liftLevel_preShift`);
  lines 37–40 (`digitPairEquiv`, `uniform_digit_pairs`).
- **`P.M76008` (cited in module):** Lines 11–15 (`digitPairEquiv`, `uniform_digit_pairs`).
