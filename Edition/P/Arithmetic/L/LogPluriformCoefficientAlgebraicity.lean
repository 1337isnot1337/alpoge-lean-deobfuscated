/- Reading edition
Uses logarithmic regularity at valuation subrings containing the base field to establish
integrality and hence algebraicity of the scalar coefficient.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace algebraic_of_log_pluriform

theorem mem_of_log_pluriform_zero_power {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} {ω} {f : K}
    {O : ValuationSubring K} (h : isLogPluriForm (L := L) (p := p) O (scaledTensorPower 0 ω f)) : f ∈ O := by
  obtain ⟨t, c, y, hc, he⟩ := h
  have hEquiv := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) he
  simp only [scaledTensorPower, map_sum, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_zero, div_one] at hEquiv
  rw [hEquiv]
  exact sum_mem fun a _ => hc a

theorem is_algebraic_of_is_integral_subring {L K : Type} [Field L] [Field K] [Algebra L K]
    (R : Subring K) (hR : R ≤ (algebraMap L K).range) {f : K} (hf : IsIntegral R f) :
    IsAlgebraic L f := by
  let e : L ≃+* (algebraMap L K).range := RingEquiv.ofBijective (algebraMap L K).rangeRestrict
    ⟨fun a b hab => (algebraMap L K).injective (congrArg Subtype.val hab),
      (algebraMap L K).rangeRestrict_surjective⟩
  have hcomp : (algebraMap L K).comp (e.symm.toRingHom.comp (Subring.inclusion hR)) =
      (RingHom.id K).comp (algebraMap R K) := by
    ext x
    have := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR x))
    exact this
  exact (IsIntegral.map_of_comp_eq _ _ hcomp hf).isAlgebraic

end algebraic_of_log_pluriform

theorem algebraic_of_log_pluriform : AlgebraicityOfLogPluriFormDegreeZero := by
  intro L K _ _ _ p ω f h
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K //
      ((algebraMap L K).range : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact algebraic_of_log_pluriform.mem_of_log_pluriform_zero_power (h V fun a => hV ⟨a, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact algebraic_of_log_pluriform.is_algebraic_of_is_integral_subring _ (Subring.closure_le.2 le_rfl) hmem

end ArithmeticCore.imports
