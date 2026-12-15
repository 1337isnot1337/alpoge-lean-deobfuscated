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
  obtain ⟨Z, hDataZ, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, hDataZ, fun F _ _ _ S lK2 onePlusLogAbsDiscriminant lA2 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H lK2 lA2 (fun _ => onePlusLogAbsDiscriminant) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.logNorm2) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => onePlusLogAbsDiscriminant F P w - IndexSet.logNorm2 w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end ArithmeticCore.Complete2.MainInequalityConsequencesReduction
