/- Reading edition
Shows the shift chain condition passes to subsets of valuation rings, that finite-place
valuation rings of number fields are discrete valuation rings, and assembles the
normalized chart residue comparison.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace residue_comparison_normalized_charts

theorem shift_chain_condition_of_subset {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : ShiftChainCondition 𝒜 T) (hST : S ⊆ T) : ShiftChainCondition 𝒜 S := by
  intro c hc
  obtain ⟨J, hJSpec, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP hPCond => hJSpec f hf P (hST hP) hPCond, hu⟩

theorem is_discrete_valuation_ring_of_finite_place {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have hOEq : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst hOEq
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end residue_comparison_normalized_charts

theorem residue_comparison_normalized_charts : ResidueComparisonOfNormalizedCharts := by
  intro b hAdmissible28 hTransferVanish hTransferAux ta F _ _ P w O j hO hj hGood
  have := residue_comparison_normalized_charts.is_discrete_valuation_ring_of_finite_place w O hO
  obtain ⟨𝒳, Z, t, i, z, hXSpec, hZSpec, hpb, hci, het, hpre⟩ := hGood
  obtain ⟨hint, e, he, hloc⟩ := hTransferAux F P.C O 𝒳 t i hXSpec hpb
  have := b.hChartReduction F P.C O 𝒳 t i hXSpec hpb
  obtain ⟨𝒜, hASpec, hAEq⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, hWords, hWordsAux⟩ := b.words' F P.C
  obtain ⟨eL, hKernelEq⟩ := (b.hKernelInput F P.C).2
  have hValSubringEq : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing2 y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (hKernelEq y).1.symm)
  have hinj : ∀ y y' : P.C.X, localRing2 y = localRing2 y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((hKernelEq y).1.trans (h.trans (hKernelEq y').1.symm)))
  refine hAdmissible28 F P.C.field P.C.genus2 w O j hO hgen hj.1 𝒜 (hWords P.x).1 (valuationRingsAt (P.Δ : Set P.C.X)) hASpec
    (fun f => (hj.2 f).trans (by rw [← hWordsAux P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = localRing2 y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((hWordsAux P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((hTransferVanish F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [hValSubringEq y W hW]
    exact (eL y).2
  · refine residue_comparison_normalized_charts.shift_chain_condition_of_subset hAEq ?_
    have key : ∀ y ∈ (insert P.x.centre2 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = localRing2 y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' localRing2 y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.centre2 (Set.mem_insert _ _) _ (hWordsAux P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end ArithmeticCore.SmoothCurveData
