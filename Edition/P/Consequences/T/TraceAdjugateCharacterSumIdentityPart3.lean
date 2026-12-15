/- Reading edition
Evaluates the additive character sum over matrices orthogonal to a nonzero ψ under the
trace adjugate pairing as p³ times the indicator that X is a scalar multiple of ψ.
-/

module
public import P.Consequences.M.MatrixTracePairingOrthogonalityPart3

@[expose] public section

namespace ArithmeticResults

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem sum_addChar_orthogonal_eq_indicator_span {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, (if traceAdjugatePairing Y ψ = 0 then ZMod.stdAddChar (traceAdjugatePairing X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, X = k • ψ then 1 else 0) := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hind : ∀ a : ZMod p, (if a = 0 then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ c : ZMod p, ZMod.stdAddChar (c * a) := by
    intro a
    rw [AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    split_ifs <;> simp [hp]
  have key : ∀ Y, (if traceAdjugatePairing Y ψ = 0 then ZMod.stdAddChar (traceAdjugatePairing X Y) else 0) =
      (p : ℂ)⁻¹ * ∑ c : ZMod p, ZMod.stdAddChar (traceAdjugatePairing Y (X + c • ψ)) := by
    intro Y
    rw [← boole_mul, hind, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [trace_pairing_add_right, trace_pairing_smul_right, AddChar.map_add_eq_mul, trace_pairing_symm Y X,
      mul_comm]
  rw [Finset.sum_congr rfl fun Y _ => key Y, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_char_trace_pairing]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hc : ∀ c : ZMod p, (k • ψ + c • ψ = 0) ↔ (-k = c) := by
      intro c
      rw [← add_smul, smul_eq_zero, or_iff_left hψ, neg_eq_iff_add_eq_zero, add_comm]
    simp_rw [hc, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
  · have hz : ∀ c : ZMod p, X + c • ψ ≠ 0 := fun c hc =>
      h ⟨-c, by rw [neg_smul, eq_neg_iff_add_eq_zero, hc]⟩
    simp [hz]

end ArithmeticResults
