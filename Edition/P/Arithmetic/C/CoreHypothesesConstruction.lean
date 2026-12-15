/- Reading edition
Assembles the core bundle of curve function field hypotheses by collecting many previously
established component results into a single structure.
-/

import P.Arithmetic.A.AdeleIndexDifferenceFormula
import P.Arithmetic.E.ElementsWithPrescribedOrderSigns
import P.Arithmetic.C.CharpolyResidueFactorizationOverPlaces
import P.Arithmetic.E.ExtendingDerivationsToCompositum
import P.Arithmetic.C.ConstantFieldBaseChange
import P.Arithmetic.C.ConstantExtensionTransferAssembly
import P.Arithmetic.C.ConstantFieldExtensionGenusComparison
import P.Arithmetic.P.PlacesOverConstantExtensions
import P.Arithmetic.N.NoetherianValuationRingsOfFunctionFields
import P.Arithmetic.D.DivisorDegreeAndPrincipalZero
import P.Arithmetic.C.CanonicalDivisorDimension
import P.Arithmetic.N.NegativeDegreeSectionsVanish
import P.Arithmetic.P.PlaceRingsAsLocalizations
import P.Arithmetic.S.SeparableDerivationExtension
import P.Arithmetic.D.DerivationExtensionDualNumbers
import P.Arithmetic.D.DerivationConstantField
import P.Arithmetic.A.AdelicFunctionalsAsLocalResidues
import P.Arithmetic.L.LaurentExpansionAtUniformizer
import P.Arithmetic.D.DerivationLaurentCoefficients
import P.Arithmetic.L.LaurentExpansionRingHom
import P.Arithmetic.F.FiniteSupportStepProof
import P.Arithmetic.D.DerivationFrameExistence
import P.Arithmetic.G.GaloisTransitivityOnPlacesAbove
import P.Arithmetic.C.CanonicalSectionsStepProof
import P.Arithmetic.L.LocalRiemannHurwitzForCanonicalDivisors
import P.Arithmetic.G.GaloisActionOnPlaces
import P.Arithmetic.N.NonconstantPoleStepProof
import P.Arithmetic.I.IntegralClosureStepProof
import P.Arithmetic.R.RepartitionMembershipAndSerreDuality
import P.Arithmetic.C.CurveFieldFiniteExtensions
import P.Arithmetic.F.FiniteGenerationStepProof
import P.Arithmetic.L.LocalParameterDivisibility
import P.Arithmetic.C.CanonicalDivisorLocalOrder
import P.Arithmetic.S.SectionsMembershipStepProof
import P.Arithmetic.R.RiemannRochSpaceDimensionBound
import P.Arithmetic.R.RiemannRochAssemblyFromAxioms
import P.Arithmetic.I.IntegralConstantsStepProof
import P.Arithmetic.F.FiniteExtensionOfCurveField
import P.Arithmetic.N.NormsOfIntegralElementsOverPlaces
import P.Arithmetic.D.DiscreteValuationOrderAxioms
import P.Arithmetic.B.BasePointFreePencilTrick
import P.Arithmetic.P.PrimitiveDifferentialModelStep
import P.Arithmetic.P.PoleDivisorDegree
import P.Arithmetic.P.PoleSpaceDimensionGrowth
import P.Arithmetic.R.RiemannRochPullbackExtension
import P.Arithmetic.P.PrincipalShiftDimension
import P.Arithmetic.A.AdelicRiemannRochAssembly
import P.Arithmetic.R.RamificationIndexStepProof
import P.Arithmetic.R.RationalFunctionFieldGenus
import P.Arithmetic.S.SectionsOfLargeDegreeDivisors
import P.Arithmetic.R.RegularDifferentialsAsCanonicalSpace
import P.Arithmetic.R.ResidueBasicProperties
import P.Arithmetic.D.DerivationRankStepProof
import P.Arithmetic.R.ResidueOfExactDifferential
import P.Arithmetic.R.ResidueIndependenceOfUniformizer
import P.Arithmetic.T.TateResidueTraceOnAdeles
import P.Arithmetic.R.ResidueFunctionalOnAdeles
import P.Arithmetic.R.RiemannRochStepProof
import P.Arithmetic.P.PlacesSeparatedByFunctions
import P.Arithmetic.A.ApproximationWithPrescribedOrders
import P.Arithmetic.P.PlacesAboveDegreeSum
import P.Arithmetic.T.TateResidueTraceFormula
import P.Arithmetic.F.FinitePotentTraceCommutatorVanishing
import P.Arithmetic.T.TensorDomainAlgClosed
import P.Arithmetic.F.FinitePotentTraceIndependence
import P.Arithmetic.G.GenusInvarianceUnderFieldIsomorphism
import P.Arithmetic.P.PlaceTransportAlongIsomorphism
import P.Arithmetic.R.ResidueFieldIsConstants
import P.Arithmetic.W.WeakApproximationPlaces
import P.Arithmetic.A.AdeleMultiplicationDualityPairing
import P.Arithmetic.R.RationalFunctionFieldIsCurve
import P.Arithmetic.R.RationalFunctionFieldPlaces
import P.Arithmetic.L.LinearIndependenceOfPlaceSeparatedElements
import P.Arithmetic.N.NonconstantZeroStepProof

namespace ArithmeticCore.ValuedFunctionFields

theorem core_hypotheses_hold : FunctionFieldInputs := by
  have hBase29 : NonconstantFiniteExtension := finite_extension_of_curve
  have hSetupA : derivationExtendsAlgebraic := derivation_extension_of_separable
  have hSetupB : derivationExtendsTranscendental := derivation_extends_simple
  have hSetupC : RationalFunctionFieldIsCurve := ratFunc_is_curve_function_field
  have hInit7 : PlaceRingIsDVR := place_ring_isNoetherian hBase29
  obtain ⟨hCore9, hLeft9, hRight9, hTop9, hBottom⟩ := order_axioms_of_dvr hInit7
  have hCover22 : subValUpperTailOne := residue_constant_exists hInit7 hBase29 hCore9 hLeft9 hRight9 hTop9
  have hLift17 : NonconstantHasZero := nonconstant_zero_step hInit7 hBase29 hCore9 hTop9
  have hLiftExt2 : infinitePlaces2 := nonconstant_pole_step hLift17 hCore9 hLeft9 hRight9 hTop9
  have hDiffBase : PlacesSeparated := places_separated_step hInit7 hCore9 hTop9
  have hDiffStep2 : IsolatingFunctionExists := exists_function_with_prescribed_signs hDiffBase hCore9 hLeft9 hRight9 hTop9
  have hDiffFull : weakApproximation := weak_approximation hDiffStep2 hCore9 hLeft9 hRight9 hTop9 hBottom
  have hEnergy3 : ZeroDegreeBound := finite_degree_bound_from_independence hDiffFull hBase29 hCore9 hLeft9 hRight9 hTop9
    hBottom hCover22
  have hEnergyBound4 : orderFiniteSupport := finite_support_step hEnergy3 hCore9 hRight9
  have hLiftBound7 : regularEverywhereConst := integral_constants_step hLift17 hCore9 hLeft9 hRight9 hTop9
  have hGrid2 : memRRSpaceIff := sections_membership_step hCore9 hLeft9 hRight9
  obtain ⟨grid2, hGridSpec⟩ := riemannRoch_space_finite_dim hGrid2 hCore9 hLeft9 hRight9 hTop9 hBottom hCover22
    hLiftBound7
  have hGridLocal : PolePowerSectionsLowerBound := pole_space_dimension_bound hBase29 hGrid2 grid2 hGridSpec hCore9 hLeft9 hRight9
    hTop9 hEnergyBound4 hDiffFull
  have hGluing2 : poleDegreeEqFinrank := poleDivisor_degree_property hGridLocal hEnergy3 grid2 hGridSpec hBase29 hEnergyBound4 hCore9
  have hGluingBound : principalDegreeZero := principal_degree_zero_step hGluing2 hEnergyBound4 hCore9 hLeft9 hRight9 hTop9
  have hGlobal2 : RiemannInequality := riemannRoch_dimension_bound hGridLocal hGluing2 hGluingBound grid2 hGridSpec hGrid2 hEnergyBound4 hCore9
    hLeft9 hRight9 hTop9 hDiffFull
  have hDiffGrid : CohomologyDimDifference := index_difference_formula hDiffFull grid2 hGridSpec hGrid2 hCore9 hLeft9
    hRight9 hTop9 hBottom hCover22
  have hAssembly : AdelicRiemannRoch := adelic_riemann_roch hDiffGrid hGlobal2 grid2 hGridSpec hGluingBound hGrid2 hDiffFull hCore9 hLeft9
    hRight9 hTop9 hCover22 hBottom
  have hAssemblyBound : WeilDifferentialsProportional := duality_statement_proof hAssembly grid2 hGridSpec hGrid2 hGluingBound hEnergyBound4 hCore9
    hLeft9 hRight9 hTop9
  obtain ⟨lattice4, hLatticeSpec2⟩ := laurent_expansion_properties2 hCore9 hLeft9 hRight9 hTop9 hCover22 hBottom
  have hLatticeCount : laurentEmbedding := laurent_embedding_step lattice4 hLatticeSpec2 hCore9 hLeft9 hRight9 hTop9
    hCover22
  have hMatrixBase : integralClosureIff := integral_closure_step hInit7 hDiffBase hLift17 hCore9 hLeft9 hRight9 hTop9
    hBase29
  have hFrame19 : ExistsDerivationOfNonconstant := frame_existence hBase29 hSetupA hSetupB
  have hFrameAux : derivationUnique := derivation_kernel_constants hBase29 hSetupA
  have hFrameMatrix : DerivationPoleBound := place_ring_localization hMatrixBase hBase29 hFrame19 hCore9 hLeft9 hRight9
    hTop9 hCover22 hDiffBase
  have hLatticeFrame : derivationLaurentCoeffs := derivation_expansion_step hFrameMatrix lattice4 hLatticeSpec2 hLatticeCount
    hFrame19 hFrameAux hCore9 hLeft9 hRight9 hTop9 hCover22
  have hCompat25 : DifferentialFiniteSupport := local_parameter_main hEnergyBound4 hGluing2 hLatticeFrame hLatticeCount hFrameAux hCore9 hLeft9
    hRight9 hTop9 hBottom
  have hValSub2 : canonicalOrderUniformizer := canonical_divisor_local_order hLatticeFrame hLatticeCount hFrameAux hCore9 hBottom hCompat25 hFrame19
    hLeft9 hRight9 hTop9
  have hLatticeDual : residueIndepUniformizer := residue_independent_of_uniformizer hLatticeCount hLatticeSpec2 lattice4 hLatticeFrame hFrameAux
    hFrame19 hCore9 hLeft9 hRight9 hTop9 hCover22
  have hFrameExt : residueFrameChange := derivation_rank_step hFrameAux
  obtain ⟨basis5, hBasisSpec5, hBasisBound4⟩ := residue_basic_properties hLatticeCount lattice4 hLatticeSpec2 hLatticeDual
    hValSub2 hCore9 hLeft9 hRight9 hTop9 hCover22 hBottom
  have hDualCount : residueLogDeriv := residue_exact_step hLatticeCount lattice4 hLatticeFrame hLatticeDual hFrameAux hCore9
    hBottom hLeft9 hRight9 hTop9
  have hNormBase : PotentTraceRestriction := finitePotent_trace_well_defined
  have hNormExt : TateCommutatorVanishes := trace_commutator_vanishes hNormBase
  have hNormLattice : TateResidueFormula := tate_residue_formula_step hNormBase hLatticeCount lattice4 hLatticeSpec2 hLatticeFrame
    hFrameAux hCore9 hLeft9 hRight9 hTop9 hCover22 hBottom
  have hNormFull : residueTheorem := residue_trace_of_finite_poles hEnergyBound4 hNormExt hNormLattice hNormBase hAssembly hLiftBound7 hGrid2
    grid2 hCore9 hLeft9 hRight9 hTop9 hBottom hDiffFull hFrameExt
  have hDualBase : ResidueFunctionalExists := residue_functional_extension hNormFull basis5 hBasisSpec5 hCompat25 hValSub2 hCore9 hLeft9
    hRight9 hTop9
  have hDualAssembly : ResidueCriterionForApproximation := functional_eq_residue_sum hAssemblyBound hDualBase hAssembly basis5 hBasisSpec5 hBasisBound4 hValSub2
    hGrid2 hDiffFull lattice4 hCore9 hLeft9 hRight9 hTop9 hBottom hCover22
  have hDualGlue : SerreDualityDim := serre_duality_dim hDualAssembly hAssembly hDualBase hGrid2 grid2 basis5
    hBasisSpec5 hBasisBound4 hValSub2 hDiffFull hCore9 hLeft9 hRight9 hTop9 hBottom
  have hFrameCompat2 : DifferentialsDimEqCanonical := regular_differentials_finrank_eq hFrame19 hFrameAux hValSub2 hGrid2 hCompat25 hLatticeFrame
    hCore9 hLeft9 hRight9 hTop9 hBottom
  have hWeights4 : RiemannRochFormula := riemann_roch_step hAssembly hDualGlue hFrameCompat2 hLiftBound7 hGrid2
    grid2 hRight9
  have hWeightBound17 : canonicalDegree := canonical_divisor_dimension hWeights4 hLiftBound7 hGrid2 grid2 hRight9
  have hWeightGluing : rrSpaceNegDegree := negative_degree_sections_trivial hGluingBound hEnergyBound4 hGrid2 hCore9
  obtain ⟨weight11, hWeightSpec3, hWeightPos8⟩ := riemann_roch_of_axioms hWeights4 hWeightBound17 hWeightGluing grid2 hGridSpec hGrid2
    hGluingBound hEnergyBound4 hCore9 hFrame19 hLiftExt2
  have hWeightEnergy : strongApproximation := prescribed_pole_function_exists hEnergyBound4 hWeights4 weight11 hDiffFull hGrid2
    hWeightGluing hCore9 hLeft9 hRight9 hTop9 hFrame19
  have hWeightGlobal : genusZeroCoordinate := canonical_sections_step hWeights4 hWeightBound17 weight11 hGluing2 hGrid2 hGluingBound hEnergyBound4 hCore9
    hFrame19 hLeft9 hRight9 hTop9
  have hDiffModel : BasePointFreePencilTrick := primitive_differential_model_step hGrid2 hCore9 hLeft9 hRight9 hTop9
  have hDiffWeights : basePointFreeSurjective := mem_pair_span_of_large_degree hDiffModel hWeights4 weight11 hWeightGluing hGrid2 grid2 hCore9
    hFrame19
  have hRegBase : rationalPlacesClassified := rational_places_classification hSetupC hInit7 hCore9 hLeft9 hRight9 hTop9
  have hRegFull : rationalGenusZero := rational_genus_step hSetupC hRegBase hWeightBound17 hValSub2 hCore9 hLeft9 hRight9 hTop9
    hBottom hFrame19
  have hAuxA2 : finiteExtCurve := transcendence_degree_step hBase29
  have hAuxB2 : subfieldCurve := finite_generation_step hBase29
  have hRegular23 : orderPullbackRamification := ramification_index_step hCore9 hLeft9 hRight9 hTop9 hBottom
  have hRegularExt : fundamentalIdentity := places_above_degree_sum hRegular23 hGluing2 hWeightEnergy hEnergyBound4 hLiftBound7 hLift17 hCore9
    hLeft9 hRight9 hTop9
  have hRegularDiff : pullbackRRSpaceIff := pullback_mem_riemannRoch_iff hRegular23 hRegularExt hGrid2 hCore9 hLeft9 hRight9 hTop9
    hBottom
  have hRegularMatrix : normOrderSum := norm_integral_over_places hRegularExt hRegular23 hMatrixBase hCore9 hLeft9 hRight9 hTop9 hBottom
    hCover22 hDiffFull
  have hRegularCover : charpolyReduction := residue_charpoly_eq_prod_places hRegularExt hRegular23 hRegularMatrix hMatrixBase hCover22 hCore9
    hLeft9 hRight9 hTop9 hDiffFull
  have hLeftReg : RiemannHurwitzFormula2 := riemann_hurwitz_canonical hRegularExt hRegular23 hWeightBound17 hValSub2 hFrame19 hSetupA hCompat25
    hLatticeFrame hLatticeCount hCore9 hLeft9 hRight9 hTop9 hBottom hEnergyBound4
  have hWeightAux10 : pluricanonicalGenerates := large_degree_sections_consequence hWeights4 hWeightBound17 weight11 hWeightSpec3 hAuxB2 hRegularExt hRegular23
    hLeftReg hGluing2 hGrid2 hEnergyBound4 hCore9 hLeft9 hRight9 hTop9
  have hAuxC2 : TensorSquareIsDomain := tensor_self_isDomain hBase29
  have hAuxD2 : existsBaseExtension := curveFunctionField_base_change hBase29
  have hLocalBase2 : placesBaseExtension := constant_extension_places_unramified hInit7 hCore9 hLeft9 hRight9 hTop9 hBottom
    hMatrixBase hLift17 hRegular23
  have hFrameSetup : derivationsExtendBase := exists_derivation_extension_compositum hSetupA hSetupB
  have hFrameLocal : rrDimBaseInvariant := genus_mono_constant_extension hFrameSetup hValSub2 hFrameAux hTop9 hCore9 hLeft9 hRight9
    hBottom hCover22 hLiftExt2 hCompat25 lattice4 hLatticeFrame hLatticeCount hLocalBase2 hGrid2 grid2
    hWeights4 hWeightBound17 weight11 hGridSpec hFrame19
  have hLocalLift3 : genusBaseInvariant := riemann_roch_constant_extension_transfer weight11 hLiftExt2 hFrameLocal hFrameSetup
    hLocalBase2 hValSub2 hWeights4 hCompat25 hFrame19
  have hInertiaBase : orderTransport := transport_order_and_residue hCore9 hLeft9 hRight9 hTop9
  have hInertiaAux : transportCurveGenus := genus_invariant_of_iso hInertiaBase hBase29
  have hInertiaReg : galoisTransitive := galois_transitive_on_places hRegularExt hRegular23 hDiffFull hInertiaBase hRegularMatrix hCore9
    hLeft9 hRight9 hTop9
  have hInertia2 : InertiaCardAndCharacterInjectivity := inertia_fixed_residue hInertiaReg hRegularExt hRegular23 hInertiaBase hLatticeCount hLatticeSpec2
    lattice4 hCore9 hLeft9 hRight9 hTop9 hCover22
  exact
    { existence3 := hCore9
      dualSpan := hLeft9
      valZero := hRight9
      hMemIff := hTop9
      valNeZero := hBottom
      valMul := hCover22
      finiteSupport2 := hEnergyBound4
      gluingBound := hGluingBound
      liftBound2 := hLiftBound7
      liftExt := hLiftExt2
      poleDegree := hGluing2
      valMul2 := hFrame19
      valInv := hFrameAux
      finiteDim := grid2
      spaceMono := hGrid2
      degreeMul := hWeights4
      degreeAdd := hWeightBound17
      regFull := hRegFull
      regBase := hRegBase
      latticeCount := hLatticeCount
      latticeWitness := lattice4
      latticeSpec := hLatticeSpec2
      latticeFrame := hLatticeFrame
      latticeDual := hLatticeDual
      frameExt := hFrameExt
      normFull := hNormFull
      dualCount := hDualCount
      diffAux := hDualAssembly
      diffFull := hDiffFull
      weightEnergy := hWeightEnergy
      regularExt := hRegularExt
      regular6 := hRegular23
      regularBasis := hLeftReg
      regularMatrix := hRegularMatrix
      regularCover := hRegularCover
      inertiaReg := hInertiaReg
      inertia := hInertia2
      matrixBase := hMatrixBase
      weightData3 := hDiffModel
      weightAux := hWeightAux10
      auxD := hAuxD2
      localChart3 := hAuxC2
      localLift2 := hLocalLift3
      localBase := hLocalBase2
      frameLocal := hFrameLocal
      frameSetup := hFrameSetup
      inertiaBase := hInertiaBase
      inertiaAux := hInertiaAux
      valSub2 := hValSub2
      auxA := hAuxA2
      auxB2 := hAuxB2
      basisData3 := basis5
      basisSpec := hBasisSpec5
      basisBound := hBasisBound4
      weightGluing := hWeightGluing
      weightData := weight11
      weightSpec2 := hWeightSpec3
      weightPos := hWeightPos8
      weightGlobal := hWeightGlobal
      diffWeights := hDiffWeights
      regularDiff := hRegularDiff
      setupA := hSetupA
      setupB := hSetupB }

end ArithmeticCore.ValuedFunctionFields
