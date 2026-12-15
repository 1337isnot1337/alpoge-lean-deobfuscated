/- Reading edition
Specializes a bounded-degree family inequality to one divisor and uses place restriction
formulas and exceptional set hypotheses to derive the target inequality.
-/

module
public import P.Arithmetic.F.FinitePlaceSumsAndExceptionalSets

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.MainInequalityConsequencesReduction
open NumberField Module TopologicalSpace Variety2

theorem single_divisor_place_transfer (hW : WeilFunctionFiniteSupport) (hU : GenericProperClosedFacts) (hS : SumLogNormAbovePlacesBound)
    (h : boundedDegreeLocalHeightBound) : boundedDegreeProximityBound := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, hCoeffZero, hRest⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, hDataZ, hInclusion3, hDZero⟩ := exists_proper_closed_superset_support hU D Z₀ hCoeffZero
  refine ⟨Z, hDataZ, fun S lK2 onePlusLogAbsDiscriminant lA2 hLMem2 hLD hlAux => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hRest lK2 lA2 (fun _ => onePlusLogAbsDiscriminant) hLMem2 hlAux (fun _ => hLD)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have hPD : P.pt ∉ D.support2 := fun hx => hP (hDZero hx)
  obtain ⟨T, hTS, hT⟩ := exists_finset_restricted_finsum (hW k V D onePlusLogAbsDiscriminant hLD F P hPD)
    (fun w : IndexSet F => ∃ v ∈ S, w.IsCompatibleOver v)
  have key := hC₀ F hF P (fun hx => hP (hInclusion3 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => onePlusLogAbsDiscriminant F P w - w.logNorm2), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.logNorm2) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have hMain7 : onePlusLogAbsDiscriminant.proximity P S = (∑ w ∈ T, onePlusLogAbsDiscriminant F P w) / finrank k F := by
    rw [LocalHeight2.proximity, hT]
  rw [hMain7]
  linarith

end ArithmeticCore.Complete2.MainInequalityConsequencesReduction
