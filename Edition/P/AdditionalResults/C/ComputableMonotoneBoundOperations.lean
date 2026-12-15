/- Reading edition
Proves closure of computable monotone functions under arithmetic operations and
composition, and constructs bounds strictly exceeding their arguments.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.C.ComputableNatArithmetic
import P.AdditionalResults.T.ThetaGrowthAndLatticeConditions

namespace Model4.H

open NumberField AbelianVarietyArithmetic Hypotheses Matrix Complex

def IsComputableMonotone2 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem IsComputableIncreasingBound.toComputableMonotone (h : IsComputableIncreasingBound f) : IsComputableMonotone2 f := ⟨h.1, h.2.1⟩

theorem computable_monotone_const (k : ℕ) : IsComputableMonotone2 fun _ => k := ⟨.const _, monotone_const⟩

theorem computable_monotone_id : IsComputableMonotone2 fun n => n := ⟨.id, monotone_id⟩

theorem IsComputableMonotone2.add (h : IsComputableMonotone2 f) (k : IsComputableMonotone2 g) : IsComputableMonotone2 fun n => f n + g n := ⟨ComputableNatArith.computable_add h.1 k.1, h.2.add k.2⟩

theorem IsComputableMonotone2.mul (h : IsComputableMonotone2 f) (k : IsComputableMonotone2 g) : IsComputableMonotone2 fun n => f n * g n :=
  ⟨ComputableNatArith.computable_mul h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem IsComputableMonotone2.pow (h : IsComputableMonotone2 f) (k : IsComputableMonotone2 g) : IsComputableMonotone2 fun n => (f n + 1) ^ g n :=
  ⟨ComputableNatArith.computable_pow (ComputableNatArith.computable_add h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem IsComputableMonotone2.comp (h : IsComputableMonotone2 f) (k : IsComputableMonotone2 g) : IsComputableMonotone2 fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem IsComputableIncreasingBound.at (h : IsComputableIncreasingBound f) (k : IsComputableMonotone2 g) : IsComputableMonotone2 fun n => f (g n) := h.toComputableMonotone.comp k

theorem IsComputableMonotone2.of_lt_self (h : IsComputableMonotone2 f) (k : ∀ n, n < f n) : IsComputableIncreasingBound f := ⟨h.1, h.2, k⟩

theorem IsComputableMonotone2.add_self_add_one_bound (h : IsComputableMonotone2 f) : IsComputableIncreasingBound fun n => f n + n + 1 :=
  ((h.add computable_monotone_id).add (computable_monotone_const 1)).of_lt_self fun n => by omega

variable {L : ComplexSubfield} [NumberField L] {m n : ℕ}
end Model4.H
