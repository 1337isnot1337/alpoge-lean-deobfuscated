/- Reading edition
Iterates the chain length reduction from the polynomial base case and bounds the resulting
expression by a tower of three powers of two.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting

open Filter Topology Set

lemma zero_bound_mono {N q D B B' : ℕ} (h : boundedAlgField N q D B) (hB : B ≤ B') : boundedAlgField N q D B' :=
  fun ι _ _ L H P h1 h2 h3 h4 h5 => (h ι L H P h1 h2 h3 h4 h5).trans hB

lemma zero_bound_of_chain_induction (hB : FiniteDegreeClosureCardBound) (hR : ChainLengthReduction) (S q : ℕ) : ∀ N D, N + q ≤ S → 2 ≤ S →
    boundedAlgField N q D ((6 * S) ^ q * (2 * (S + 1) * ((8 * S) ^ q * (D + 1))) ^ ((S + 1) * S)) := by
  induction q with
  | zero =>
    intro N D h _
    have hN : N ≤ S := by omega
    refine zero_bound_mono (hB N D) ?_
    rw [pow_zero, pow_zero, one_mul, one_mul]
    refine (Nat.pow_le_pow_left (m := 2 * (S + 1) * (D + 1)) (by gcongr) _).trans
      (Nat.pow_le_pow_right (by positivity) (by gcongr))
  | succ q ih =>
    intro N D h h2
    refine zero_bound_mono (hR N q D _ (ih (N + 1) _ (by omega) h2)) ?_
    have h3 : 4 * (N + 2) * (D + 1) + 1 ≤ 8 * S * (D + 1) := by
      have : (4 * (N + 2) + 1) * (D + 1) ≤ 8 * S * (D + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    rw [← mul_assoc, pow_succ' (6 * S), pow_succ (8 * S), mul_assoc ((8 * S) ^ q)]
    have h4 : N + 1 ≤ S := by omega
    gcongr

theorem zero_bound_of_base_and_reduction : ThetaAlgebraicityFromTorsion → FiniteDegreeClosureCardBound → ChainLengthReduction → HasZeroCountBound := by
  intro hA hB hR ι _ _ S L H P ⟨hSizeCondition, hS, hC⟩ hH hP
  refine (zero_bound_of_chain_induction hB hR S L.length _ S hS (by omega) ι L H P rfl rfl hC hH hP).trans ?_
  have h4 : ∀ x, 16 ≤ x → x ^ 4 ≤ 2 ^ x := fun x => (hA.2.2 0 0 x 0).2.2
  have h5 : ∀ x, 16 ≤ x → 8 * x ≤ 2 ^ x := fun x hx => by
    refine le_trans ?_ (h4 x hx)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hx 3))
  have hSizeBound := h5 S hSizeCondition
  have hq : L.length ≤ S := by omega
  have a1 : (6 * S) ^ L.length ≤ (2 ^ S) ^ S :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) hq)
  have a2 : (8 * S) ^ L.length ≤ (2 ^ S) ^ S :=
    (Nat.pow_le_pow_left hSizeBound _).trans (Nat.pow_le_pow_right (by positivity) hq)
  have a3 : 2 * (S + 1) * ((8 * S) ^ L.length * (S + 1)) ≤ 2 ^ S * ((2 ^ S) ^ S * 2 ^ S) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul a2 (by omega))
  refine (Nat.mul_le_mul a1 (Nat.pow_le_pow_left a3 _)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
  show _ ≤ 2 ^ 2 ^ 2 ^ S
  refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ (h5 (2 ^ S) (by omega)))
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (h4 S hSizeCondition))
  have hSSqLeFourth : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSCubeLeFourth : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end PfaffianCounting
