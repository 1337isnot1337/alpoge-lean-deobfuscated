/- Reading edition
Proves algebraicity over independent generators of full transcendence degree and applies
finite coefficient descent to data from an intermediate field.
-/

import P.Arithmetic.L.LogFrameSpecializationHeightEstimate

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height
open ArithmeticCore.ImportedLogarithmicSpecialAck.LocalHeightBound ArithmeticCore.ImportedLogarithmicSpecialAck.PartialSpecialization

namespace ArithmeticCore.PluriformRegularity

theorem isAlgebraic_of_indep_of_trdeg {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : HasTrdeg2 L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have hAlgIndep : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    hAlgIndep.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem descend_of_finite_coefficients : FiniteDescentOfAdjoinAndAlgebraicity → SubfieldHeightBound2 := by
  classical
  intro hMain L K _ _ _ _ X Δ p m E τ f T₀ hE hInput
  set tauVals : Fin p → K := fun a => (τ a : K) with hAlgIndep8
  set fVals : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have hDataSpec : Δ.toImported.HasIndependentRegularPowers m tauVals fVals := hInput
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have hTail := ImportedLogarithmicSpecialAck.local_jacobian_data_of_frame_and_wedge ImportedLogarithmicSpecialAck.local_normal_crossing_frame ImportedLogarithmicSpecialAck.wedge_independence_and_evaluation
  have hTailBound := ImportedLogarithmicSpecialAck.jacobian_comparison_of_compactness ImportedLogarithmicSpecialAck.valuation_cover_compactness ImportedLogarithmicSpecialAck.exists_compatible_valuationSubring hTail
  obtain ⟨hτ, -, -⟩ := hTail L K X Δ.toImported p m tauVals fVals hDataSpec
  obtain ⟨D, r', u, G, placeSet, S, C₁, hD, hu, hGNonneg, hRelation⟩ := hTailBound L K X Δ.toImported p m tauVals fVals hDataSpec
  obtain ⟨witness, hg⟩ := ne_zero_and_algebraic_independent_ratios Δ.toImported hDataSpec
  have hsub : IntermediateField.adjoin L (Set.range tauVals ∪ Set.range fVals) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image fVals ∪ T₀.image (fun a : E => (a : K)) ∪ placeSet
  obtain ⟨A₁, hA₁⟩ := hMain L K (Set.range tauVals) T₁
  obtain ⟨A₂, hA₂⟩ := hMain L K (Set.range tauVals ∪ Set.range fVals) placeSet
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have hAdjoinMem6 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, hAdjoinMem6 a ha⟩, rfl⟩
  have hAOneField := hA₁ kf fun a ha => hrange a (by simp [ha])
  have hATwoField := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := ImportedLogarithmicSpecialAck.IntegralRatioFiniteness.exists_fin_trans_basis_of_fg hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have hAlgebraic : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range tauVals)) (a : K) :=
    isAlgebraic_of_indep_of_trdeg E τ hE hτ
  have hTOneMemE : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (hGNonneg a ha)
  have hTOneAlgebraic : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range tauVals)) a := fun a ha =>
    (hAOneField a ha).2 (hAlgebraic ⟨a, hTOneMemE a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let pointSet : Finset K := T₀.image (fun a : E => (a : K)) ∪ placeSet
  have hEvalSubsetTOne : pointSet ⊆ T₁ := by
    intro a ha
    simp only [pointSet, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', hSubset24, hFrameMemUnion, hFH⟩ := specialization_height_bound3 kf K p m r r' tauVals fVals t D' u S' pointSet hk ht
    (hτ.restrictScalars hinj) witness (hg.restrictScalars hinj)
    (fun i => hTOneAlgebraic _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (hATwoField _ ((hu b).2 i)).1 (hGNonneg _ ((hu b).2 i))⟩)
    (fun a ha => hTOneAlgebraic a (hEvalSubsetTOne ha))
  have hAdjoinLe : IntermediateField.adjoin kf (Set.range tauVals ∪ Set.range fVals) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have hFrameMemE : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (hFrameMemUnion a ha).elim (fun h => hTOneMemE a (hEvalSubsetTOne h)) fun h => hAdjoinLe h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (hSubset24 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd hDecomp hMemA hq hGood a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => hMemA ⟨a, hFrameMemE a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hSumEq : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => hAdjoinMem6 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := hRelation F z T hDecomp (fun a ha => hz a (hSubset24 (Finset.mem_union_right _ ha))) hGood
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [hSumEq]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end ArithmeticCore.PluriformRegularity
