/- Reading edition
Shows that a property holding above an iterated growth function propagates along jumps,
then combines many imported analytic, field and sum product inputs into top level
conclusions.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.T.TransferCertificateStepStatements

@[expose] public section

namespace ArithmeticCore.V.Vojta
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem HoldsAbove.at {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : Good G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.projective_bound_le_discr_factor hij)

theorem HoldsAbove.next {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : Good G) (hi : i ≤ 99 := by norm_num) :
    HoldsAbove (jump2 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.iterate_le_of_le_ninety_nine hi b).trans (h' b)

theorem Good.holds_above_succ_of_lift (hG : Good G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : HoldsAbove G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_of_iterate_bound i h')

theorem Good.holds_above_jump_of_iterated_lift (hG : Good G) (h : ∀ G', IteratedLift 1 G^[99 ^ 0] G' → P G') : HoldsAbove (Vojta.jump2 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open Size2 in
theorem iterated_lift_main_assembly : SizeEstimatesOfThreeJumps := by
  intro arithmetic independence count dependent relative root base cramer above quot span simple deriv norm relation hEtale3 etale
    normal minpoly integral exists_relation_nonzero_residue G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have am := h₀.holds_above_succ_of_lift 0 fun _ h => arithmetic _ _ h
  have co := h₀.holds_above_succ_of_lift 0 fun _ h => count _ _ h
  have de := h₀.holds_above_succ_of_lift 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have valuation_condition_algebraic_iff := h₀.holds_above_succ_of_lift 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have hZero5 := h₁.holds_above_jump_of_iterated_lift fun _ h => independence _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.holds_above_jump_of_iterated_lift fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((valuation_condition_algebraic_iff.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace valuation_condition_algebraic_iff := (valuation_condition_algebraic_iff.next h₀).next h₁
  have isAscending := h₂.holds_above_succ_of_lift 0 fun _ h => root _ _ h
  have hDistLe6 := h₂.holds_above_succ_of_lift 1 fun _ h => base _ _ h (isAscending.at h₂ 1)
  have cr := h₂.holds_above_succ_of_lift 0 fun _ h => cramer _ _ h (am.at h₂ 0) (hZero5.at h₂ 0)
  have exists_fourth_roots := h₂.holds_above_succ_of_lift 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have le_shifted_pow_of_exponent_le := h₂.holds_above_succ_of_lift 2 fun _ h => quot _ _ h (hZero5.at h₂ 2) (de.at h₂ 2) (hDistLe6.at h₂ 2) (exists_fourth_roots.at h₂ 2)
  have sp := h₂.holds_above_succ_of_lift 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (hZero5.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (exists_fourth_roots.at h₂ 3) (le_shifted_pow_of_exponent_le.at h₂ 3)
  have stateLabels := h₂.holds_above_succ_of_lift 0 fun _ h => simple _ _ h
  have coordWeight := h₂.holds_above_succ_of_lift 1 fun _ h => deriv _ _ h (am.at h₂ 1) (hZero5.at h₂ 1) (stateLabels.at h₂ 1)
  have nm := h₂.holds_above_succ_of_lift 0 fun _ h => norm _ _ h (hZero5.at h₂ 0)
  have re := h₂.holds_above_succ_of_lift 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have intervalProjection2 := h₂.holds_above_succ_of_lift 1 fun _ h => etale _ _ h hEtale3 (re.at h₂ 1)
  have it := h₂.holds_above_succ_of_lift 4 fun _ h => integral _ _ h minpoly (hZero5.at h₂ 4) (valuation_condition_algebraic_iff.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.holds_above_succ_of_lift 0 fun _ h => exists_relation_nonzero_residue _ _ h (hZero5.at h₂ 0) (valuation_condition_algebraic_iff.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (hZero5.next h₂) _ hG.2, (de.next h₂) _ hG.2, (valuation_condition_algebraic_iff.next h₂) _ hG.2, (le_shifted_pow_of_exponent_le.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (stateLabels.next h₂) _ hG.2, (coordWeight.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (intervalProjection2.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open TransferCertificate in
theorem analytic_inputs_assembly (jump_iterate_property : UniformSelection.WittPolynomialInputs.QuantitativeInputs) (lattice : UniformSelection.Core.latticeIndependence)
    (hIndependent2 : QuotientClosure.IdealLogApproximation) (denominator : QuotientClosure.SmallHeightExistence) (generic2 : PeriodRepresentation.CoordinateExistence)
    (fixed : WittConstruction.ApproxFixedPointExists) (polynomial_root_lifting : WittConstruction.PolynomialRootLifting) (clear : WittConstruction.HomogeneousClearing) (hUnramified : AuxiliaryTower.frameConstructionStatement)
    (witt_auxiliary_poly_exists_of_prime : ∀ (p : ℕ) [Fact p.Prime], UniformSelection.Approximation3.ChartTreeReductionBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (choice : AuxiliaryTower.AuxiliaryTowerChoice)
    (height : QuotientHeightBoundOfLift) (wide : relationToWittVanishing) (sectionFamily_exists : liftedProductChainWeightBound) (algebra : productChainToMultipointVanishing)
    (importedLogarithmicSpecialBound : liftedSpecializationHeightBound) (transferCert : latticeToResiduesAndSmallRows) (slope_one_ingredients : vanishingToModularRelation)
    (hForward : quantitativeWittMembershipBound) (decomposition2 : WeightedCopiesToRelationOfBounds) (merge : residueToUnitAdjustment) (jacobianMatrix : DegreeOneQuotientStep)
    (input : specializationToDegreeOneMembership) (combine4 : DegreeOneTransferOfAuxiliaryBounds) (towerCombinationSystem : henselRootWeightStep) (trace : powerSumMembershipStep)
    (weights : powerSumPolynomialStep) (base : powerSumAuxiliaryStep) (three_step_transfer : auxiliaryWittTransferStep) (lifts : PeriodTransferOfLevelDownwardClosure)
    (cover : AllDegreesTransferOfDegreeOne) (wittGeomLift : perturbationFamilyStep) (taylor : derivativeCoordStabilityStep)
    (elimination_bounds_of_lift : derivativeIdealLiftStep) (family : derivativeShiftCoordStep) (Lemmas2 : projectiveActionStep)
    (classes : auxiliaryFromLabelsStep) (count : BoundedLabelCountOfLift) (forms2 : labelFamilyEffectiveStep) (formula : labelHeightAlgebraicityStep)
    (gate : placeSumConclusionStep) : ModelRelationOfPrimeSelection := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have wi := h₀.holds_above_succ_of_lift 0 fun _ h => wide _ _ h hc
  have readIdx := h₀.holds_above_succ_of_lift 0 fun _ h => sectionFamily_exists _ _ h
  have al := h₀.holds_above_succ_of_lift 1 fun _ h => algebra jump_iterate_property _ _ h (readIdx.at h₀ 1)
  have sp := h₀.holds_above_succ_of_lift 0 fun _ h => importedLogarithmicSpecialBound _ _ h
  have sh := h₀.holds_above_succ_of_lift 0 fun _ h => (transferCert lattice _ _ h).2
  have st := h₁.holds_above_jump_of_iterated_lift fun _ h => slope_one_ingredients hIndependent2 _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.holds_above_jump_of_iterated_lift fun _ h => towerCombinationSystem _ _ h
  have ws := h₁.holds_above_jump_of_iterated_lift fun _ h => weights _ _ h
  have el := h₁.holds_above_jump_of_iterated_lift fun _ h => elimination_bounds_of_lift clear _ _ h
  have he := h₂.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have re := h₂.holds_above_succ_of_lift 0 fun _ h => (transferCert lattice _ _ h).1
  have killing_inv_mul := h₂.holds_above_succ_of_lift 0 fun _ h => hForward jump_iterate_property _ _ h
  have hMeasA2 := h₂.holds_above_succ_of_lift 1 fun _ h => decomposition2 _ _ h (killing_inv_mul.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have hMeetEq := h₂.holds_above_succ_of_lift 1 fun _ h => merge hIndependent2 denominator _ _ h (re.at h₂ 1)
  have hyPolar := h₂.holds_above_succ_of_lift 0 fun _ h => jacobianMatrix _ _ h
  have pairing2 := h₂.holds_above_succ_of_lift 0 fun _ h => input jump_iterate_property _ _ h (sp.at h₂ 0)
  have hZero5 := h₂.holds_above_succ_of_lift 2 fun _ h => combine4 denominator _ _ h (hMeasA2.at h₂ 2) (hMeetEq.at h₂ 2) (hyPolar.at h₂ 2) (pairing2.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.holds_above_succ_of_lift 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have hDistLe6 := h₂.holds_above_succ_of_lift 0 fun _ h => base _ _ h
  have fd := h₂.holds_above_succ_of_lift 1 fun _ h => three_step_transfer generic2 _ _ h (tr.at h₂ 1)
  have pf := h₂.holds_above_succ_of_lift 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (hDistLe6.at h₂ 3) (fd.at h₂ 3) (hZero5.at h₂ 3)
  have logDetDefect := h₂.holds_above_succ_of_lift 0 fun _ h => wittGeomLift fixed polynomial_root_lifting _ _ h
  have ta := h₂.holds_above_succ_of_lift 1 fun _ h => taylor clear _ _ h (logDetDefect.at h₂ 1)
  have fa := h₂.holds_above_succ_of_lift 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.holds_above_succ_of_lift 0 fun _ h => Lemmas2 _ _ h
  have cc := h₂.holds_above_succ_of_lift 0 fun _ h => classes _ _ h
  have cn := h₂.holds_above_succ_of_lift 0 fun _ h => count _ _ h
  have rational_phase_finite_order := h₂.holds_above_succ_of_lift 1 fun _ h => forms2 hUnramified witt_auxiliary_poly_exists_of_prime _ _ h (un.at h₂ 1)
  have cf := h₂.holds_above_succ_of_lift 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.holds_above_succ_of_lift 5 fun _ h => gate choice _ _ h (rational_phase_finite_order.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem frame_specialization_assembly (dual : DualDerivationsExist) (hDualDerivations : LogJacobianBounds.DualDerivationsExist2) (ext : LogJacobianBounds.DerivationBasisExtensionality)
    (hIntersection : LogJacobianBounds.LogJacobianRatioIntegrality) (minor : LogJacobianBounds.NonzeroLogJacobianMinor) (auxiliary : FrameSpecialization.NonsingularColumnExchange)
    (free : FrameSpecialization.IndependentRelationsSpecialize) (covers : FrameSpecialization.FrameRelationsSpecialize)
    (identities : FrameSpecialization.FrameIdentitiesSpecialize) (compare : SmallHeight.numberFieldTransferStatement) (height : QuotientHeightBoundOfLift)
    (tangent : TangentBoundsOfLift) (lift : charZeroPolynomialStatement) (etale : JacobianStatement) (rationalDerivationFrame : SumProductLiftingStatement)
    (basis : TangentBasisOfDualDerivations) (point : BoundedQuotientSpecialization) (independence : SpecialisedHeightBoundOfLift) (deriv : DerivationSizeTransferStatement)
    (generator : BoundedMonicRelationStatement) (exchange : LogJacobianComparisonStatement) (tree : ExchangeTreeOfColumnExchange)
    (model : FieldModelConstructionStatement) (gate : FrameRelationOfImportedModel) (choice : BasisExtensionOfDualDerivations) (root : IntegralLabelHeightStatement)
    (contraction : JacobianComparisonOfIntegralBound) (relation : EmbeddedRelationOfFrameRelation) (step : FieldReductionOfFrameEstimates) : DescentAlternativesOfModelRelation := by
  intro G G' hG (la : HoldsAbove G^[99 ^ 0] _) (sizeLogCost : HoldsAbove G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => tangent _ _ h
  have bounds_pull := h₀.holds_above_succ_of_lift 0 fun _ h => rationalDerivationFrame dual lift etale _ _ h (la.at h₀ 0)
  have polyOfCoeffs := h₀.holds_above_succ_of_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have limitForm := h₀.holds_above_succ_of_lift 1 fun _ h => independence _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.holds_above_succ_of_lift 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.holds_above_succ_of_lift 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.holds_above_succ_of_lift 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have normExponent := h₀.holds_above_succ_of_lift 1 fun _ h =>
    model free covers identities (tree auxiliary) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.holds_above_succ_of_lift 2 fun _ h => gate _ _ h (la.at h₀ 2) (normExponent.at h₀ 2) (sizeLogCost.at h₀ 2)
  have isAscending := h₀.holds_above_succ_of_lift 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.holds_above_succ_of_lift 1 fun _ h =>
    contraction (choice hDualDerivations ext) hIntersection minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (isAscending.at h₀ 1)
  have sr := h₀.holds_above_succ_of_lift 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (limitForm.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.holds_above_succ_of_lift 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (bounds_pull.at h₀ 4) (polyOfCoeffs.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open ExplicitBoundsAndTwoVarietyInputs in
theorem sum_product_inputs_assembly (dual : DualDerivationsExist) (ext : LogJacobianBounds.DerivationBasisExtensionality) (le : SmallHeight.PlaceLogJacobianBound)
    (euler : CenteredGaussianCombinations.IsCenteredGaussian) (sum : importedCharts.HeightBoundFromLocalEstimates) (count : importedCharts.TruncatedCountProperties)
    (height : QuotientHeightBoundOfLift) (tangent : TangentBoundsOfLift) (point : Field.BoundedQuotientSpecialization)
    (independence : Field.SpecialisedHeightBoundOfLift) (frames : TangentBoundOfLocalEstimates) (quot : QuotientJacobianOfTangentBound)
    (slot_optional_label_card_le : FrameHeightBoundOfLift) (homogenizeOn : SystemExceptionOfBoundaryException) (normal : SystemHeightOfFrameBounds) (eval_pairing_cancels : UniformBoundsOfCompatibleLeads)
    (auxiliaryValue2 : EliminationOfSystemHeight) (pairing_radical_bound : TupleHeightOfQuotientJacobian) (integers : PrimitiveSumOfTupleHeight) (zero : HomogeneousRelationsOfBoxEstimates)
    (forms2 : MapHeightOfHomogeneousRelations) (exists_derivations : HomogeneousBoundOfElimination) (field : SpecializedJacobianOfTangentBound)
    (bounds2 : PeriodChartBoundOfBoxEstimates) (transition2 : DualPeriodHeightOfChartBounds) (periodBounds_simplify : PeriodHeightOfDualBasisBound) : HeightBoundsOfTangentException := by
  intro G G' hG (la : HoldsAbove G^[99 ^ 0] _) (binaryEncode : HoldsAbove G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => tangent _ _ h
  have polyOfCoeffs := h₀.holds_above_succ_of_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have limitForm := h₀.holds_above_succ_of_lift 1 fun _ h => independence _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.holds_above_succ_of_lift 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (binaryEncode.at h₀ 1)
  have extendModuli := h₀.holds_above_succ_of_lift 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.holds_above_succ_of_lift 0 fun _ h => slot_optional_label_card_le _ _ h
  have ho := h₀.holds_above_succ_of_lift 0 fun _ h => homogenizeOn _ _ h
  have nb := h₀.holds_above_succ_of_lift 3 fun _ h => normal euler _ _ h (extendModuli.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.holds_above_succ_of_lift 4 fun _ h => auxiliaryValue2 eval_pairing_cancels _ _ h (nb.at h₀ 4)
  have tensor_map_ringHom := h₀.holds_above_succ_of_lift 3 fun _ h => pairing_radical_bound _ _ h (extendModuli.at h₀ 3)
  have it := h₀.holds_above_succ_of_lift 4 fun _ h => integers _ _ h (tensor_map_ringHom.at h₀ 4)
  have nz := h₀.holds_above_succ_of_lift 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have exists_point_coord := h₀.holds_above_succ_of_lift 1 fun _ h => forms2 _ _ h (nz.at h₀ 1)
  have hy := h₀.holds_above_succ_of_lift 5 fun _ h => exists_derivations _ _ h (exists_point_coord.at h₀ 5) (ga.at h₀ 5)
  have thetaPowerProducts := h₀.holds_above_succ_of_lift 2 fun _ h => field _ _ h (la.at h₀ 2) (limitForm.at h₀ 2) (fr.at h₀ 2)
  have quarterMin := h₀.holds_above_succ_of_lift 0 fun _ h => bounds2 _ _ h (la.at h₀ 0)
  have hOpp3 := h₀.holds_above_succ_of_lift 3 fun _ h => transition2 sum count _ _ h (la.at h₀ 3) (polyOfCoeffs.at h₀ 3) (quarterMin.at h₀ 3) (thetaPowerProducts.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (tensor_map_ringHom.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    periodBounds_simplify dual ext _ ((hOpp3.next h₀) _ hG.2)⟩

end ArithmeticCore.V.Vojta
