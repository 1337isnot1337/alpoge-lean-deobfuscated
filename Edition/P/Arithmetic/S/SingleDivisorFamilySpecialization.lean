/- Reading edition
Derives the stated single-divisor inequality by applying the assumed family inequality to
a singleton family with the same positive error parameter.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.MainInequalityConsequencesReduction
open NumberField Module TopologicalSpace Variety2

theorem single_divisor_of_family_inequality (h : uniformExceptionalLocalHeightBound) : fixedFieldProximityBound := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, hZSpec, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, hZSpec, fun F _ _ _ S hSSub hSCard hSRank hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H hSSub hSRank (fun _ => hSCard) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.logNorm2) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => hSCard F P w - IndexSet.logNorm2 w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end ArithmeticCore.Complete2.MainInequalityConsequencesReduction
