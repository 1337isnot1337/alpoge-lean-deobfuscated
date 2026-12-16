/- Reading edition
Combines valuation witnesses, atlas estimates and height transfers to derive explicit
atlas bounds and sharp and uniform height inequalities for ideals.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.M.MainAtlasBoundsAssembly

@[expose] public section

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2

structure IdealHeightPrerequisites : Prop where
  map7 : AffineValuationCenter
  comap : DivisorialComapOfAlgebraic
  base : DivisorialOverNumberField
  auxEstimate : DivisorialValuationReduction
  relations2 : DeriveIdealJacobianValuationBound
  generators : IdealSupportAndGenerators
  local_weil_equation_bound : LocalWeilBoundReduction
  hInitialCondition3 : DeriveValuationJacobianWitness
  firstPart : TransferJacobianWitnessToPlaces
  init4 : AtlasInequalityTransfer
  inputBound : IdealAtlasToHeightTransfer
  input_bound_double_exp : RemoveAuxiliaryIdeal

theorem two_jump_valuation_witness (k : EffectiveDerivationBounds.CountingPrerequisites) (l : EffectiveDerivationBounds.AuxiliaryParameterEstimates) (p : IdealHeightPrerequisites) {G : ℕ → ℕ} (h₀ : Good G)
    (additionLawsExistIff : HoldsAbove G Size2.BoxEstimates) : HoldsAbove (jump2 (jump2 G))^[99 ^ 1] BoundedValuationJacobianWitness := by
  replace additionLawsExistIff : HoldsAbove G^[99 ^ 0] Size2.BoxEstimates := additionLawsExistIff
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have hPole := l.pole (l.finite k.pole l.place)
  have ce := h₀.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have hCentre := h₀.holds_above_succ_of_lift 0 fun _ h => k.root _ _ h (additionLawsExistIff.at h₀ 0)
  have hMinpoly := h₀.holds_above_succ_of_lift 0 fun _ h => k.minpoly _ _ h (additionLawsExistIff.at h₀ 0)
  have fa := h₀.holds_above_succ_of_lift 1 fun _ h => k.factor _ _ h (additionLawsExistIff.at h₀ 1) (hCentre.at h₀ 1)
  have al := h₀.holds_above_succ_of_lift 1 fun _ h => l.logDeriv6 hPole _ _ h (additionLawsExistIff.at h₀ 1) (ce.at h₀ 1) (hMinpoly.at h₀ 1)
  have hSimple := h₀.holds_above_succ_of_lift 2 fun _ h => l.simple _ _ h (additionLawsExistIff.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have hModel := h₁.holds_above_jump_of_iterated_lift fun _ h => l.model _ _ h ((additionLawsExistIff.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((hSimple.next h₀).at h₁ 0)
  have hTransfer := h₁.holds_above_jump_of_iterated_lift fun _ h => k.logDeriv6 _ _ h ((additionLawsExistIff.next h₀).at h₁ 0) ((hCentre.next h₀).at h₁ 0)
    ((hMinpoly.next h₀).at h₁ 0)
  exact h₂.holds_above_succ_of_lift 0 fun _ h => p.hInitialCondition3 k.dual k.ext (p.auxEstimate k.pole l.place p.comap) _ _ h
    (((additionLawsExistIff.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (hTransfer.at h₂ 0) (hModel.at h₂ 0)

theorem two_jump_atlas_bounds (k : CountingPrerequisites) (s : Preliminaries) (p : IdealHeightPrerequisites) {H : ℕ → ℕ} (h₁ : Good H) (hHolds : HoldsAbove H^[99 ^ 0] WeakArithmeticEstimates)
    (fr : HoldsAbove H^[99 ^ 1] BoundedValuationJacobianWitness) :
    UniformIdealAtlasInequality (jump2 H) ∧ (HoldsAbove H^[99 ^ 0] Compatibility.AdmissiblePairPlaceSumBound → SharpIdealAtlasInequality (jump2 H)) := by
  have additionLawsExistIff : ∀ i, Size2.BoxEstimates H^[99 ^ i] := fun i => (hHolds.at h₁ i (Nat.zero_le i)).height_bounds_of_growth_lift.1
  have ce := h₁.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have hTransferZero := h₁.holds_above_succ_of_lift 0 fun _ h => k.transfer _ _ h (additionLawsExistIff 0) (hHolds.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
  have hs := h₁.holds_above_succ_of_lift 0 fun _ h =>
    k.sections _ _ h (additionLawsExistIff 0) (hHolds.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hHolds.at h₁ 0).hSections5
  have gp := h₁.holds_above_succ_of_lift 0 fun _ h => s.genericPoint _ _ h (additionLawsExistIff 0)
  have pt := h₁.holds_above_succ_of_lift 1 fun _ h => s.familyData2 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (hTransferZero.at h₁ 1)
  have hFirstHolds := h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).2 (hHolds.at h₁ 1).firstStep2
  have pa := h₁.holds_above_succ_of_lift 2 fun _ h => p.firstPart s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have hSecondHolds := h₁.holds_above_succ_of_lift 2 fun _ h => s.genericFiber s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (pt.at h₁ 2)
  have hb := h₁.holds_above_succ_of_lift 2 fun _ h => s.genericCoordinates s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have hCentreHolds := h₁.holds_above_succ_of_lift 2 fun _ h => s.dualData s.slot_optional_label_card_le s.centre _ _ h (additionLawsExistIff 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.init4 s.slot_optional_label_card_le (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.slotLabels2 s.fieldData3 (s.transcendenceBasis s.first3) k.wedge)
    (p.relations2 p.map7 s.rank k.evaluation p.base) _ _ (h₁.lift_of_iterate_bound 3 (h₁.iterate_le_of_le_ninety_nine (by norm_num)))
    (additionLawsExistIff 3) (gp.at h₁ 3) (hCentreHolds.at h₁ 3) (pa.at h₁ 3) (hSecondHolds.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (hFirstHolds.at h₁ 3), fun hTop => top.1 ?_⟩
  exact (h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).1 (hTop.at h₁ 1)).at h₁ 3

theorem explicit_atlas_bounds_holds (k : CountingPrerequisites) (k' : EffectiveDerivationBounds.CountingPrerequisites) (l : EffectiveDerivationBounds.AuxiliaryParameterEstimates) (s : Preliminaries) (p : IdealHeightPrerequisites) (w : WeakExplicitBoundStatement)
    (e : StrongExplicitBoundStatement) : ExplicitInequalities2 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, Good G → HoldsAbove G P → HoldsAbove (jump2 (jump2 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.le_jump b).trans (h₀.jump2.le_jump b)).trans (h' b)
  have a := two_jump_atlas_bounds k s p w.1.jump2.jump2 (up w.1 w.2.2) (two_jump_valuation_witness k' l p w.1 fun _ h => (w.2.2 _ h).height_bounds_of_growth_lift.1)
  have b := two_jump_atlas_bounds k s p e.1.jump2.jump2 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (two_jump_valuation_witness k' l p e.1 fun _ h => (e.2.2 _ h).weak.height_bounds_of_growth_lift.1)
  unfold ExplicitInequalities2 heightThreshold5 weakAckermannBound
  rw [three, three]
  exact ⟨⟨k.hRegular41 _ (k.hRegular41 _ (k.hRegular41 _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).firstStep2)⟩,
    k.hRegular41 _ (k.hRegular41 _ (k.hRegular41 _ w.2.1)), a.1⟩

theorem ideal_inequalities_of_explicit_bounds (k : CountingPrerequisites) (s : Preliminaries) (p : IdealHeightPrerequisites) (h₀ : Complete2.ExplicitInequalities2) (h : ExplicitInequalities2) :
    SharpIdealPairInequality ∧ UniformIdealPairInequality ∧ SharpIdealInequality := by
  have atlas := s.atlas k.primal s.embedCoordVars s.first3 (s.transcendenceBasis s.first3)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.adjoin_bounded_values s.slot_optional_label_card_le
  have of := p.inputBound s.slot_optional_label_card_le atlas
    (s.atlasData (s.linearSystem s.linearSystemData s.linearSystemSpec) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.local_weil_equation_bound s.slot_optional_label_card_le poly s.modelData2) s.placeExtension p.generators
    (p.local_weil_equation_bound s.slot_optional_label_card_le poly s.modelData2) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.input_bound_double_exp s.slot_optional_label_card_le s.embedCoordVars ((of _).1 h.1.2)⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds
