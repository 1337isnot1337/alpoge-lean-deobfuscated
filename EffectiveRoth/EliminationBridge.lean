import EffectiveRoth.WitnessParameters
import EffectiveRoth.WitnessSpecs
import RationalAbc.Certificates.Construction

/-!
# Elimination bridge for two-variable Witt polynomials

Reading edition of project 11:
- `P.M74725` (line 8): polynomial degree bound `elimBound S N = (N + S + 4) ^ (2 * S + 2)`
- `P.M75506` (lines 114–120): two-variable elimination statement `EliminationBoundProp`
- `P.M61144` (lines 8–22): derivation of `EliminationBoundProp` from `RationalAbcReading.Certificates.Elimination`
-/

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Certificates

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M61144 · lines 8–22
/-- Derives the two-variable elimination bound `EliminationBoundProp` from
the general elimination theorem `Elimination`. -/
theorem eliminationBound (hElim : Elimination) : EliminationBoundProp := by
  intro n N p _ hn hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have le : certificateDegreeBound 2 m (N + 1) ≤ elimDegreeBound (2 * m) N :=
    calc _ ≤ (N + 2 * m + 4) * (N + 2 * m + 4) * (N + 2 * m + 4) ^ (2 * m) *
          (N + 2 * m + 4) ^ (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
            (Nat.pow_le_pow_left (by omega) _)
      _ = (N + 2 * m + 4) ^ (2 * (2 * m) + 2) := by generalize N + 2 * m + 4 = x; ring
  obtain ⟨h, δ, a, b, c, e⟩ := hElim p K 2 m (N + 1) Q γ (by omega) (le.trans_lt hp) h₀
    h₁ (h₂.trans (Nat.cast_le.2 (Nat.le_succ N)))
  refine ⟨h, δ, a, b, c.trans le, ?_⟩
  convert e using 2
  push_cast
  ring

end EffectiveRothReading
