import Mathlib.Computability.Partrec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RationalAbc.Reduction

/-!
# Tower Exponentiation and Cutoff Computability

Reading edition of project 11:
- `P.M02726` (lines 1–9): iterated base-`2` tower exponentiation `tower` (`w719260`, reusing
  `RationalAbcReading.tower`).
- `P.M79687` (lines 1–12) & `P.M37572` (lines 1–12): primitive recursiveness of natural-number
  exponentiation (`PrimrecPowProp` / `w704038`, `primrec_pow` / `w391620`) and closure of
  `Computable` functions under arithmetic operations (`ComputableNatOpsProp` / `w605462`,
  `computable_natOps` / `w179588`).
- `P.M82765` (lines 22–36), `P.M41728` (lines 1–9), & `P.M69720` (lines 1–13): explicit
  polynomial number-field bridge cutoff `nfBridgeCutoff` (`w713114`) and its computability
  (`ComputableNfBridgeCutoffProp` / `w367349`, `computable_nfBridgeCutoff` / `w175059`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

namespace MordellPlaneCurvesReading.Arith

-- Project 11 · P.M02726 · lines 5–7
/-- Iterated base-`2` tower exponentiation `2 ↑↑ m` starting at `n` (`w719260`), reusing
`RationalAbcReading.tower`. -/
abbrev tower : ℕ → ℕ → ℕ := RationalAbcReading.tower

-- Project 11 · P.M79687 · lines 5–10
/-- Specification that natural-number exponentiation `(a, b) ↦ a ^ b` is primitive recursive.
(`w704038`) -/
def PrimrecPowProp : Prop := Primrec₂ fun a b : ℕ => a ^ b

/-- Specification that `Computable` functions into `ℕ` are closed under `+`, `*`, `^`, `max`,
and `-`. (`w605462`) -/
def ComputableNatOpsProp : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
      Computable (fun x => f x ^ g x) ∧ Computable (fun x => max (f x) (g x)) ∧
      Computable (fun x => f x - g x)

-- Project 11 · P.M19983 · lines 10–17 & P.M37572 · lines 6–9
section ComputabilityHelpers

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_nat_add (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_nat_const (c : ℕ) : Computable fun _ : α => c :=
  Computable.const c

end ComputabilityHelpers

-- Project 11 · P.M37572 · lines 6–9
/-- Natural-number exponentiation is primitive recursive. (`w391620`) -/
theorem primrec_pow : PrimrecPowProp :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- `Computable` functions into `ℕ` are closed under `+`, `*`, `^`, `max`, and `-`. (`w179588`) -/
theorem computable_natOps : ComputableNatOpsProp := fun _ _ _ _ hf hg =>
  ⟨computable_nat_add hf hg, computable_nat_mul hf hg, computable_nat_pow hf hg,
    Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

-- Project 11 · P.M82765 · lines 22–36
/-- Base height constant `16 * (d + 1) ^ 3` for the degree-`d` number-field integral-basis
bridge. (`w153122`) -/
def nfBridgeBaseBound (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

/-- Polynomial height constant `16 * (d + 2) ^ 5` for the number-field bridge. (`w926116`) -/
def nfBridgePolyBound (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

/-- Scale constant `128 * (k + 2) ^ 2 * (d + 2) ^ 5` for the number-field bridge. (`w269377`) -/
def nfBridgeScaleBound (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

/-- Explicit prime-selection cutoff `32 * (k + 1) ^ 2 * (nfBridgeScaleBound k k +
nfBridgePolyBound k + nfBridgeBaseBound k)` for the number-field bridge. (`w713114`) -/
def nfBridgeCutoff (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (nfBridgeScaleBound k k + nfBridgePolyBound k + nfBridgeBaseBound k)

/-- Quadratic lower bound `k ^ 2 ≤ nfBridgeCutoff k`. (`w103461`) -/
theorem sq_le_nfBridgeCutoff (k : ℕ) : k ^ 2 ≤ nfBridgeCutoff k := by
  have hpos : 0 < nfBridgeBaseBound k := by unfold nfBridgeBaseBound; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ nfBridgeCutoff k := by unfold nfBridgeCutoff; nlinarith

-- Project 11 · P.M41728 · line 7
/-- Computability specification for `nfBridgeCutoff`. (`w367349`) -/
def ComputableNfBridgeCutoffProp : Prop :=
  PrimrecPowProp → ComputableNatOpsProp → Computable nfBridgeCutoff

-- Project 11 · P.M69720 · lines 7–11
/-- `nfBridgeCutoff` is computable (given `PrimrecPowProp` and `ComputableNatOpsProp`).
(`w175059`) -/
theorem computable_nfBridgeCutoff : ComputableNfBridgeCutoffProp := fun _ _ =>
  computable_nat_mul
    (computable_nat_mul (computable_nat_const 32)
      (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1))
        (computable_nat_const 2)))
    (computable_nat_add
      (computable_nat_add
        (computable_nat_mul
          (computable_nat_mul (computable_nat_const 128)
            (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2))
              (computable_nat_const 2)))
          (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2))
            (computable_nat_const 5)))
        (computable_nat_mul (computable_nat_const 16)
          (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2))
            (computable_nat_const 5))))
      (computable_nat_mul (computable_nat_const 16)
        (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1))
          (computable_nat_const 3))))

/-- Unconditional computability of `nfBridgeCutoff`. -/
theorem computable_nfBridgeCutoff_uncond : Computable nfBridgeCutoff :=
  computable_nfBridgeCutoff primrec_pow computable_natOps

end MordellPlaneCurvesReading.Arith
