/- Reading edition
Assembles all intermediate propositions into the main classification results, including
dichotomies for stable or oscillating classes, simple dominance, tame classes and
recurrences of order at most five.
-/

import P.Roth.C.ClassificationProofPlanStatements

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem dichotomy_of_imp {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffective2 P) : ClassDichotomyEffective2 P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem stable_or_oscillating_of_degree_zero {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : maximalDominantDegree β Q = 0) : IsStableClass2 β Q ∨ IsOscillatingClass2 β Q := by
  by_cases hL : ∃ m, dominantLead2 β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have hDegZero : ∀ i ∈ maximalModulusIndices β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ maximalDominantDegree β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have hDominantEq : realDominantPart β Q x m = dominantLead2 β Q m := by
      unfold realDominantPart dominantLead2
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, hDegZero i hi]
      simp
    rw [hDominantEq]
    exact hL m

theorem main_classification_assembly (hVanishUnique : ExpPolyVanishingUnique) (hDecomp56 : ClassFormDecompositionExists)
    (aux_of_independence : CanonicityFromUniqueness) (hRoot : RealDominantRootExists) (hComplexRoot : ComplexDominantRootExists)
    (count_of_root_and_pairing : CriticalCountFromCanonical) (hSignThreshold : ComputableSignAgreementThreshold)
    (hThreshold4 : StableThresholdEffective) (hOscillating : OscillatingWindowEffective) (hCubeStep2 : CriticalNegativeEffective)
    (hAssembly2 : TameDichotomyAssembly) (hDecision : DichotomyImpliesDecision)
    (listHeight2 : ListRecurrenceIsRecurrence) :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧ PositivityStableOrOscillating2 ∧
      DominantDegreeZeroDecisions ∧ PositivityTame2 ∧ NonnegativityUpToOrderFive := by
  have hPrelim : ClassFormCanonical := aux_of_independence hVanishUnique hDecomp56
  have hLowMult : LowMultiplicityDichotomy := count_of_root_and_pairing hPrelim hRoot hComplexRoot
  have hT : ClassDichotomyEffective2 fun _ β Q => IsTameClass2 β Q := hAssembly2 hLowMult hThreshold4 hOscillating hCubeStep2
  have hClassOr : ClassDichotomyEffective2 fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q :=
    dichotomy_of_imp (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have hClassZero : ClassDichotomyEffective2 fun _ β Q => maximalDominantDegree β Q = 0 :=
    dichotomy_of_imp (fun _ _ _ h => stable_or_oscillating_of_degree_zero h) hClassOr
  refine ⟨?_, ?_, hSignThreshold, ⟨hClassOr, hDecision _ hClassOr⟩, hDecision _ hClassZero, ⟨hT, hDecision _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := hDecomp56 k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (hPrelim k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (hDecision _ hT).1
    obtain ⟨g, hg, hgSpec⟩ := (hDecision _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have hIterTame : AllNonemptyClassesSatisfy (fun _ β Q => IsTameClass2 β Q) a.length (forwardListRecurrenceTerm a init) := by
      intro r hr s β Q hClass _
      right; right; left
      have hc := (hPrelim _ _ _ _ (listHeight2 a init hl) r hr s β Q hClass).1
      have hsub : dominantMultiplicitySum β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantMultiplicitySum maximalModulusIndices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl hIterTame, hgSpec a init hl hIterTame⟩

end ArithmeticCore.Roth2.Positivity2
