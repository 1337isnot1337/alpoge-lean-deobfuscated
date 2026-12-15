import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import RationalAbc.Cutoff
import RationalAbc.Growth
import RationalAbc.Height
import RationalAbc.UniformTransfer

/-!
# Explicit Cutoff Constants and Polynomial-Exponent Bounds

Reading edition of project 11:
- `P.M26061` (lines 1–79): split explicit cutoff multipliers `cutoffLocalMultiplier` (`w400066`),
  `scaledCutoffArg` (`w482136`), `amplifiedCutoffArg` (`w395421`), and
  `amplifiedCutoffMultiplier` (`w338964`), reusing `RationalAbcReading.auxiliaryHeight`
  (`w885786`), `RationalAbcReading.inputScale` (`w673512`),
  `RationalAbcReading.amplificationFactor` (`w783123`), `RationalAbcReading.explicitGrowth`
  (`w257939`), `RationalAbcReading.intermediateScaleBound` (`w724269`), and
  `RationalAbcReading.UniformTransfer.PointwiseTransfer` (`w126023`).
- `P.M38066` (lines 1–61): base-`X` power-bound calculus `PowBound` (`w098372`) and explicit
  exponent bounds for `2 ^ logRadius (50 * d * 2) ^ 2` (`powBound_two_pow_logRadius_sq` /
  `w593280`) and `auxiliaryHeight (50 * d) 2 E` (`powBound_auxiliaryHeight` / `w682212`).

In `P.M26061`, `w453945` and `w420403` routed the rule-system local estimate through
`intermediateScaleBound` to separate the additive cutoff `explicitGrowth` from the smaller
multiplicative factor `cutoffLocalMultiplier`. In the standalone `RationalAbc` architecture, that
interface is captured by `SplitPreliminarySelectionProp` together with
`RationalAbcReading.UniformTransfer.PointwiseTransfer`.

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

namespace MordellPlaneCurvesReading.Arith

open RationalAbcReading
open RationalAbcReading.UniformTransfer

/-! ### Split Cutoff Multipliers and Uniform Transfer (`P.M26061`) -/

section SplitCutoffs

-- Project 11 · P.M26061 · lines 6–10
/-- Inner polynomial multiplier `(100 * m ^ 3) ^ 12` appearing in the `Q` slot of the Mordell
prime-selection cutoffs. (`w400066`) -/
def cutoffLocalMultiplier (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12

/-- Scaled argument `(k + 1) * auxiliaryHeight c n E ^ 2` passed into local growth bounds.
(`w482136`) -/
def scaledCutoffArg (c n E k : ℕ) : ℕ := (k + 1) * auxiliaryHeight c n E ^ 2

/-- Amplified argument `scaledCutoffArg ((2 * s + 3) * a) n (inputScale s k)
(amplificationFactor a s n k)`. (`w395421`) -/
def amplifiedCutoffArg (a s n k : ℕ) : ℕ :=
  scaledCutoffArg ((2 * s + 3) * a) n (inputScale s k) (amplificationFactor a s n k)

/-- Split multiplicative cutoff `(cutoffLocalMultiplier (amplifiedCutoffArg a s n k) + 1) *
amplificationFactor a s n k`. (`w338964`) -/
def amplifiedCutoffMultiplier (a s n k : ℕ) : ℕ :=
  (cutoffLocalMultiplier (amplifiedCutoffArg a s n k) + 1) * amplificationFactor a s n k

/-- `amplifiedCutoffMultiplier` coincides with `RationalAbcReading.amplifiedGrowth` applied to
`scaledGrowth (fun _ => cutoffLocalMultiplier)`. -/
theorem amplifiedCutoffMultiplier_eq_amplifiedGrowth (a s n k : ℕ) :
    amplifiedCutoffMultiplier a s n k =
      amplifiedGrowth (scaledGrowth (fun _ => cutoffLocalMultiplier)) a s n k :=
  rfl

-- Project 11 · P.M26061 · lines 17–76 (standalone RationalAbc counterpart)
/-- Standalone split-threshold preliminary selection predicate corresponding to `P.M26061`
(`w453945`, `w420403`) and `P.M10611` (`w377850`): the `J₀` slot carries `max (explicitGrowth n
(amplifiedCutoffArg a s n k)) (amplifiedCutoffMultiplier a s n k)`, while the `Q` slot carries only
`amplifiedCutoffMultiplier a s n k`. -/
def SplitPreliminarySelectionProp : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ),
    Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card φ ≤ a →
    0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
    PreliminarySelection ι κ φ n s k
      (max (explicitGrowth n (amplifiedCutoffArg a s n k)) (amplifiedCutoffMultiplier a s n k))
      (amplifiedCutoffMultiplier a s n k)

/-- Combining `SplitPreliminarySelectionProp` with `PointwiseTransfer` produces `PrimeSelection
WeightedPoint.terminalVanishing` with separated `(J₀, Q)` thresholds. -/
theorem primeSelection_of_splitPreliminary
    (bridge : PointwiseTransfer) (preliminary : SplitPreliminarySelectionProp)
    {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s a k : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hExtι : Fintype.card (ExtendedVariables ι φ s) ≤ a)
    (hExtκ : Fintype.card (ExtendedRelations κ φ s) ≤ a)
    (hExtφ : Fintype.card φ ≤ a)
    (ha : 0 < a) (haExt : a ≤ extendedSize k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    PrimeSelection WeightedPoint.terminalVanishing ι κ φ n s k
      (max
        (max (explicitGrowth n (amplifiedCutoffArg a s n (extendedSize k)))
          (amplifiedCutoffMultiplier a s n (extendedSize k)))
        ((10 ^ 4 * k ^ 8 * (amplifiedCutoffMultiplier a s n (extendedSize k) + 1)) ^ 2))
      (amplifiedCutoffMultiplier a s n (extendedSize k) + 1) := by
  obtain ⟨-, -, -, hn', hs', -, -⟩ := extended_size_bounds hι hκ hφ hn hnk hs
  exact bridge ι κ φ n s k _ _ hι hκ hφ hn hnk hs
    (preliminary (ExtendedVariables ι φ s) (ExtendedRelations κ φ s) φ n s a (extendedSize k)
      hExtι hExtκ hExtφ ha haExt hn hn' hs')

/-- Re-export of `RationalAbcReading.intermediateScaleBound` (`w724269`) for `explicitGrowth`. -/
theorem cutoff_intermediateScaleBound : IntermediateScaleBound :=
  intermediateScaleBound

/-- Re-export of `RationalAbcReading.cutoff_bound` from `RationalAbc.Cutoff`. -/
theorem rational_abc_cutoff_bound : CutoffBound :=
  cutoff_bound

end SplitCutoffs

/-! ### Power-Bound Calculus and Auxiliary Height Exponents (`P.M38066`) -/

section PowerBounds

-- Project 11 · P.M38066 · lines 7–26
/-- Bound `a ≤ X ^ e` for tracking polynomial-in-`X` cutoff exponents. (`w098372`) -/
structure PowBound (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace PowBound

variable {X e e' a b : ℕ}

/-- Monotonicity in the exponent `e ≤ e'` when `2 ≤ X`. (`mono`) -/
theorem mono (hX : 2 ≤ X) (h : PowBound X e a) (he : e ≤ e') : PowBound X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩

/-- Monotonicity in the bounded quantity `b ≤ a`. (`v558824`) -/
theorem of_le (h : PowBound X e a) (hb : b ≤ a) : PowBound X e b :=
  ⟨hb.trans h.le⟩

/-- Multiplicative closure adding exponents. (`mul`) -/
theorem mul (h : PowBound X e a) (h' : PowBound X e' b) : PowBound X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩

/-- Power closure multiplying exponents. (`pow`) -/
theorem pow (h : PowBound X e a) (b : ℕ) : PowBound X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩

/-- Additive closure increasing the exponent by `1` when `2 ≤ X`. (`add`) -/
theorem add (hX : 2 ≤ X) (h : PowBound X e a) (h' : PowBound X e b) :
    PowBound X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans
    (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩

/-- Incrementing `a` by `1` increases the exponent by `1` when `2 ≤ X`. (`v639272`) -/
theorem succ (hX : 2 ≤ X) (h : PowBound X e a) : PowBound X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩

/-- Constant bound `a ≤ 30 ^ e` gives `PowBound X e a` when `30 ≤ X`. (`const`) -/
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : PowBound X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩

end PowBound

-- Project 11 · P.M38066 · lines 30–61
/-- Explicit `X ^ 22` bound on `2 ^ logRadius (50 * d * 2) ^ 2` when `1 ≤ d` and `30 * d ≤ X`.
(`w593280`) -/
theorem powBound_two_pow_logRadius_sq {X d : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    PowBound X 22 (2 ^ logRadius (50 * d * 2) ^ 2) := by
  have h30 : 30 ≤ X := by omega
  have h₁ : logRadius (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold logRadius
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : PowBound X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (PowBound.const (a := 2 ^ 26) h30 6 (by norm_num))).of_le ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

/-- Explicit `X ^ (1860000 * d)` bound on `auxiliaryHeight (50 * d) 2 E` when `1 ≤ d`, `30 * d ≤ X`,
and `PowBound X 4608 E`. (`w682212`) -/
theorem powBound_auxiliaryHeight {X d E : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X)
    (hE : PowBound X 4608 E) :
    PowBound X (1860000 * d) (auxiliaryHeight (50 * d) 2 E) := by
  have h30 : 30 ≤ X := by omega
  have hc := powBound_two_pow_logRadius_sq hd hX
  have hc' : PowBound X 22 (logRadius (50 * d * 2) ^ 2) := hc.of_le Nat.lt_two_pow_self.le
  have hb : PowBound X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold auxiliaryHeight
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((PowBound.const (a := 4) h30 1 (by norm_num)).mul (hc.pow _)).mul
    (((((PowBound.const (a := 128 * 2 ^ 3) h30 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end PowerBounds

end MordellPlaneCurvesReading.Arith
