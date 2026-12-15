/- Reading edition
Defines prime lattice approximation and derives it from standard scale hypotheses or a
canonical frame reduction for expression lists with bounded total atom count.
-/

import P.Arithmetic.I.InfiniteDepthScalingConclusion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta ArithmeticCore.E.InfiniteDepthScaling
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

open LiftedConstraints in
def GoodPrimeFilter (T : RuleSystem) (s : CoordinateModels.InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) (𝒲 : List (LatticeExpression (FieldInequalityAt T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
    ∃ L : LatticeModel2 T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p) (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
          (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
          PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.approximatesStageValues T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m Q' : ℕ} {𝒲 : List (LatticeExpression (LiftedConstraints.FieldInequalityAt T))}

theorem primeFilter_of_std (K : ValueContext d T.n) (hK : K.Std) (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) :
    GoodPrimeFilter T s m Q' K.J 𝒲 := by
  have bounded_filtration_laws : UniversalFiltrationBounds := slope_one_ingredients.bounded_filtration_laws infinite_depth_scaling_laws
  have firstConsequence : UniversalLocalFactorNetworkLaws := slope_one_ingredients.firstConsequence infinite_depth_scaling_laws bounded_filtration_laws
  have auxiliaryInput : gradedFamilyOfGeodesicProfile := slope_one_ingredients.auxiliaryInput infinite_depth_scaling_laws
  have secondConsequence : representationMetricEstimates := slope_one_ingredients.secondConsequence infinite_depth_scaling_laws bounded_filtration_laws
  have sideInput : coordinateShearRenamingExistence := slope_one_ingredients.sideInput infinite_depth_scaling_laws
  have stepInput : coordinateShearInvariance := slope_one_ingredients.stepInput infinite_depth_scaling_laws
  have stepConsequence : pairedWeightShearInvariance := slope_one_ingredients.stepConsequence infinite_depth_scaling_laws stepInput
  have extraInput : singleStepContractionLaws := slope_one_ingredients.extraInput infinite_depth_scaling_laws
  have combinedConsequence : IntegralRepresentation := slope_one_ingredients.combinedConsequence infinite_depth_scaling_laws firstConsequence auxiliaryInput secondConsequence
  have upperBound : upperLengthBound := slope_one_ingredients.upperBound infinite_depth_scaling_laws
  have towerBound5 : localLiouvilleInequality := slope_one_ingredients.towerBound5 infinite_depth_scaling_laws
  have initialInput : layeredChainIndexLaws := slope_one_ingredients.initialInput infinite_depth_scaling_laws
  have initialAux : layeredChainShearLaws := slope_one_ingredients.initialAux infinite_depth_scaling_laws initialInput
  have hInitialConsequence : layeredWeightEstimates := slope_one_ingredients.hInitialConsequence infinite_depth_scaling_laws initialInput
  have initialStep : supportedWeightExtensionBound := slope_one_ingredients.initialStep infinite_depth_scaling_laws initialInput hInitialConsequence
  have initialFirstConsequence : boundedProductExpansionExistence := slope_one_ingredients.initialFirstConsequence infinite_depth_scaling_laws initialInput firstConsequence
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := slope_one_ingredients.uniform_integral_group_laws infinite_depth_scaling_laws initialInput bounded_filtration_laws combinedConsequence
  have initialExtraConsequence : LayeredContractionConclusion := slope_one_ingredients.initialExtraConsequence infinite_depth_scaling_laws initialInput extraInput
  have hLocalShift : ForwardChainAndDisplacementOfGrowth := slope_one_ingredients.hLocalShift infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence extraInput initialExtraConsequence
  have stage_reduction : RenamedShearBound := slope_one_ingredients.stage_reduction infinite_depth_scaling_laws initialInput initialAux auxiliaryInput
  have secondaryConsequence : NegLocalValueFunctionalBoundsOfGrowth := slope_one_ingredients.secondaryConsequence infinite_depth_scaling_laws hLocalShift
  have hTop11 : LocalValueUpperBoundOfGrowth := slope_one_ingredients.hTop11 infinite_depth_scaling_laws bounded_filtration_laws hLocalShift stage_reduction secondaryConsequence
  have combinedInitialStep : expansionWeightedLowerBound := slope_one_ingredients.combinedInitialStep infinite_depth_scaling_laws initialInput hInitialConsequence initialStep firstConsequence auxiliaryInput secondConsequence
  have secondarySideConsequence : smallShearDisplacementExistence := slope_one_ingredients.secondarySideConsequence infinite_depth_scaling_laws initialInput initialAux sideInput hLocalShift
  have combinedInitialConsequence : towerPointComparisonBounds := slope_one_ingredients.combinedInitialConsequence infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence
  have combinedStepConsequence : towerPointShearDisplacementBound := slope_one_ingredients.combinedStepConsequence infinite_depth_scaling_laws initialInput firstConsequence auxiliaryInput secondConsequence stepInput
  have initialSideConsequence : exponentBoundsAndShearRenamings := slope_one_ingredients.initialSideConsequence infinite_depth_scaling_laws initialInput initialAux sideInput
  have independentInput : nearFixedUnderInverseRenaming := slope_one_ingredients.independentInput infinite_depth_scaling_laws
  have hPairedProcess : ScaledShearNondegeneracyAndTranslation := slope_one_ingredients.hPairedProcess infinite_depth_scaling_laws
  have auxiliaryStep : reductionStabilizerLaws := slope_one_ingredients.auxiliaryStep infinite_depth_scaling_laws hPairedProcess
  have hWeightedDegree2 : weightedDegreeLowerBound := slope_one_ingredients.hWeightedDegree2 infinite_depth_scaling_laws initialInput hInitialConsequence bounded_filtration_laws firstConsequence auxiliaryInput secondConsequence
  have firstStepConsequence : existsStepWithValueLowerBound := slope_one_ingredients.firstStepConsequence infinite_depth_scaling_laws bounded_filtration_laws firstConsequence
  have hFrameEvaluation : frameEvaluationExistence := slope_one_ingredients.hFrameEvaluation infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence bounded_filtration_laws firstStepConsequence
  have linkedConsequence : scaledStepReductionEstimate := slope_one_ingredients.linkedConsequence infinite_depth_scaling_laws hInitialConsequence bounded_filtration_laws hPairedProcess
  have jointInput : reductionApproximationLatticeLaws := slope_one_ingredients.jointInput infinite_depth_scaling_laws
  have initialJointConsequence : LocalApproximationLatticeLaws := slope_one_ingredients.initialJointConsequence infinite_depth_scaling_laws initialInput auxiliaryInput jointInput
  have linkedStepConsequence : frameEvaluationReductionEstimates := slope_one_ingredients.linkedStepConsequence infinite_depth_scaling_laws firstConsequence stepConsequence linkedConsequence jointInput
  have jointConclusion : RenamingControl := slope_one_ingredients.jointConclusion infinite_depth_scaling_laws auxiliaryStep initialJointConsequence linkedStepConsequence
  have upperBoundConsequence : expressionValueGramUpperBound := slope_one_ingredients.upperBoundConsequence infinite_depth_scaling_laws bounded_filtration_laws firstConsequence jointConclusion upperBound
  have corner : RectangleThreshold := slope_one_ingredients.corner infinite_depth_scaling_laws initialInput firstConsequence auxiliaryInput secondConsequence
  have independentConsequence : BoundedExpressionReduction := slope_one_ingredients.independentConsequence infinite_depth_scaling_laws bounded_filtration_laws independentInput jointConclusion
  have jointStepConsequence : stageValueLowerBound := slope_one_ingredients.jointStepConsequence infinite_depth_scaling_laws initialJointConsequence linkedStepConsequence
  have congruence : UniformityBounds := slope_one_ingredients.congruence infinite_depth_scaling_laws initialInput hInitialConsequence bounded_filtration_laws firstConsequence stepConsequence hWeightedDegree2 linkedConsequence initialJointConsequence linkedStepConsequence
  have liouville : Liouville := slope_one_ingredients.liouville infinite_depth_scaling_laws initialInput firstConsequence stepConsequence auxiliaryInput secondConsequence towerBound5 jointConclusion upperBoundConsequence corner
  have reduction : FrobeniusPointReduction := slope_one_ingredients.reduction infinite_depth_scaling_laws initialInput auxiliaryInput initialJointConsequence linkedStepConsequence
  have first_ingredient : ExpressionAtomBound := slope_one_ingredients.first_ingredient infinite_depth_scaling_laws
  have second_ingredient : EvaluationInput := slope_one_ingredients.second_ingredient infinite_depth_scaling_laws
  have pairedConsequence : BoundedCoreSlope := slope_one_ingredients.pairedConsequence infinite_depth_scaling_laws first_ingredient second_ingredient
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components initialInput initialFirstConsequence uniform_integral_group_laws hLocalShift hTop11 combinedInitialStep
    secondarySideConsequence combinedInitialConsequence combinedStepConsequence initialSideConsequence
  have hN : K.Admissible6 := hK.num
  obtain ⟨hFormula, hlen, -⟩ := first_ingredient T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.one_le_mul_N
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeQ : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hLogHeight2
  have hMAux2 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_integerLogHeight_le hLogHeight2).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeQ) hN.j_pos.le))
  obtain ⟨a, haM, hAProp⟩ := hCombined K T.dep T.τ hK hFormula (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMAux2
  refine ⟨a.q, a.q.2, haM, (hN.joinShiftedUnit a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := second_ingredient T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := hFrameEvaluation a hK hFormula
  have hsAux7 : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω := fun r hr =>
    hAProp r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := pairedConsequence T a V s m Q' y e hN hT hQ hQ' hy hsAux7 (independentConsequence a hN hFormula V)
    (jointStepConsequence a hN hFormula V) (congruence a hK hFormula V) (liouville a hN hFormula V)
  refine ⟨L, ?_⟩
  let g : LiftedConstraints.FieldInequalityAt T → G.StageDatum T.dep (T.ι → ℤ) :=
    G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => rescaledVector a.q a.weights5 y e v.1
  have hValid : ∀ x ∈ 𝒲.map (fun x => x.map g), x.everyAtom a.withinBounds := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeExpression.everyAtom.compose_sum (q := fun i => a.withinBounds (g i)) (fun i hi => (LatticeExpression.everyAtom_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hAtomCount2 : ((𝒲.map fun x => x.map g).map atomCount).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (atomCount ∘ fun x : LatticeExpression (LiftedConstraints.FieldInequalityAt T) => x.map g) = atomCount := funext fun x => atomCount_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPBound2, hPrimeBound, hTwoPLe, E', hEPrime, hReductionBound⟩ :=
    reduction a hN hFormula V (𝒲.map fun x => x.map g) M hValid hAtomCount2 hM hMAux2
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => hPrimeBound (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounds_in_terms_of_lam
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, eventually_ne_zero_of_coord_one a.q a.weights5 0 E',
    ?_, ?_, (hPairedProcess ((P : ℕ) ^ T.n) a.q a.weights5 0 E' hunit).1 hEPrime, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact hPrimeBound (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hTwoPLe h
  · rw [hN.sig_sq_eq_kappa_prime]
    exact K.S.exact P hPBound2
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_mul_q_pow_le_of_lt_real (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.logEventually
    linarith [hσ.1, hN.qpow_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.eventually_lam_pos]) 3
      _ ≤ _ := (hN.joinShiftedUnit P hPBound2).1
  · intro y' hy'
    have hfr : ∀ v, G.survives T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (eventually_ne_zero_of_coord_one a.q a.weights5 0 E') =
        eventually_ne_zero_of_coord_one a.q a.weights5 (rescaledVector a.q a.weights5 y e v) E' := fun v =>
      (hPairedProcess ((P : ℕ) ^ T.n) a.q a.weights5 (rescaledVector a.q a.weights5 y e v) E' hunit).2 _ fun l =>
        zmod_pow_mul_eq (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hOneLeM6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_real_pos 4) (by positivity), hQEq]
      have hPowExpand : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [hPowExpand]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeM6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hReductionBound _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomCount_map] at h1
    have h2 : (x.map g).eval (fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.stageSubspace (K.S.ζ' P) (eventually_ne_zero_of_coord_one a.q a.weights5 0 E') K.sig) := by
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2]
      congr 1
      funext i
      show (K.S.ζ' P (eventually_ne_zero_of_coord_one a.q a.weights5 (rescaledVector a.q a.weights5 y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.survives T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (eventually_ne_zero_of_coord_one a.q a.weights5 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem primeFilter_of_frameReduction {S : FrobeniusData d T.n} {b C : ℕ} {J t : ℝ} (pre : FrameReduction S b C J t (100 * m ^ 3))
    (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m))
    (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) : GoodPrimeFilter T s m Q' J 𝒲 :=
  have bounds2 : FrameReductionEstimates := slope_one_ingredients.stepOne infinite_depth_scaling_laws
  have composed_coordinate_bound_le_ack : frameNumericalBounds := slope_one_ingredients.stepTwo infinite_depth_scaling_laws bounds2
  primeFilter_of_std (frameValueContext S b J t (100 * m ^ 3)) ⟨composed_coordinate_bound_le_ack _ _ _ _ _ _ pre, slope_one_ingredients.stepThree infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre,
    slope_one_ingredients.stepFour infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre, slope_one_ingredients.stepFive infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end ArithmeticCore.PrimeBounds
