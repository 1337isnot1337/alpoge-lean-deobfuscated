/- Reading edition
Shows that a valuation unit satisfying an integral polynomial congruence with unit leading
coefficient also satisfies one whose derivative evaluates to a unit.
-/

import P.Arithmetic.H.HeightBoundReductionChain

open Polynomial

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem aeval_mem_of_coeff_mem4 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : ε ∈ O) {Q : E[X]} (hQ : ∀ i, (Q.coeff i : L) ∈ O) : aeval ε Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hQ i) (pow_mem hε i)

private theorem valuation_nat_cast_eq_one_of_ne_zero {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {m : ℕ} (hm : m ≠ 0) : O.valuation (m : L) = 1 := by
  have hMNeZero : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have hinv : (m : L)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k L), ← map_inv₀]
    exact hk _
  have hu : IsUnit (⟨(m : L), natCast_mem O m⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨(m : L)⁻¹, hinv⟩ : O) (Subtype.ext (by simp [hMNeZero]))
  exact (O.valuation_eq_one_iff _).mp hu

theorem exists_residue_relation_unit_deriv2 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hε : O.valuation ε = 1)
    (h : ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (aeval ε Q) < 1 ∧
      O.valuation (aeval ε (derivative Q)) = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hEpsMem : ε ∈ O := (O.valuation_le_one_iff ε).mp hε.le
  have hP : ∃ n, ∃ Q : E[X], Q.natDegree = n ∧ (∀ i, (Q.coeff i : L) ∈ O) ∧
      O.valuation (Q.leadingCoeff : L) = 1 ∧ O.valuation (aeval ε Q) < 1 :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, rfl, hQ⟩
  obtain ⟨Q, hQFirst, hQSecond, hQl, hQLast⟩ := Nat.find_spec hP
  refine ⟨Q, hQSecond, hQLast, ?_⟩
  have hDegNeZero : Q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, leadingCoeff_C] at hQl
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hQLast
    exact absurd hQl (ne_of_lt hQLast)
  have hDerivCoeffMem : ∀ i, ((derivative Q).coeff i : L) ∈ O := fun i => by
    rw [coeff_derivative]
    push_cast
    exact mul_mem (hQSecond _) (add_mem (natCast_mem O i) (one_mem O))
  have hle : O.valuation (aeval ε (derivative Q)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (aeval_mem_of_coeff_mem4 hEpsMem hDerivCoeffMem)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hLeadVal : O.valuation ((derivative Q).leadingCoeff : L) = 1 := by
    rw [leadingCoeff_derivative]
    push_cast
    rw [map_mul, hQl, valuation_nat_cast_eq_one_of_ne_zero hk hDegNeZero, one_mul]
  have hMinDeg := Nat.find_min' hP ⟨derivative Q, rfl, hDerivCoeffMem, hLeadVal, hlt⟩
  rw [natDegree_derivative, ← hQFirst] at hMinDeg
  omega

end ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent
