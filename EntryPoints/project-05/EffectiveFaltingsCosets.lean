import Statements.EffectiveFaltingsCosets
import P.AdditionalResults.D.DegreeBoundedExceptionalCosets

/-!
The proof translates abelian varieties, coordinate charts, logarithmic forms and group
laws between the public and imported formulations, then identifies the constants
defining the effective Vojta bound. These equivalences transfer the explicit height
estimates, Ackermann bounds and degree bounds for exceptional cosets to the public
statement.

Source · project-05 · Statements.EffectiveFaltingsCosetsProved · lines 1–219
-/

namespace ReadingEdition.EffectiveFaltingsCosetsAdapter

open AbelianSetting2 (importedAdditionLawsExist importedOffCosetsWith importedExplicitOffCosetsBound)
open AbelianSetting2 (importedAckermannOffCosetsBound importedOffCutCosetsWith importedCutOutInWeightTheorem)
open AbelianSetting2 renaming
  Algebraic2 → importedAlgebraic,
  Ground2 → importedGround,
  specMap2 → importedSpecMap,
  value2 → importedValue,
  AbelianVariety2 → importedAbelianVariety,
  importedAdditionLawsExistProof → importedAdditionLawsTheorem
open ArithmeticCore.V.Vojta (importedBaseBound importedVojtaBound)
open ArithmeticCore.V.Vojta renaming
  jump2 → importedJump,
  Bounded2 → importedBounded,
  Exceptional2 → importedExceptional,
  AlgOfSize2 → importedAlgOfSize
open ArithmeticCore.Specialization16 renaming
  IsTangentData → importedTangent
open ArithmeticResults.GeneratedCotangent2 renaming
  specialise2 → importedSpecialise
open ArithmeticResults.LogCotangent2 (importedLogForms importedCosetsUniform importedCosetListWith)
open ArithmeticResults.LogCotangent2 renaming
  Homogeneous2 → importedHomogeneous,
  Interior2 → importedInterior,
  logValue2 → importedLogValue,
  Sized2 → importedSized,
  coeffHeight2 → importedCoeffHeight
open AbelianSetting2.AbelianVariety2 (importedCharts)
open ArithmeticResults.LogCotangent2.importedLogForms (importedGroupLaw)
open ArithmeticCore.ConstantTuple2 (importedConstantSizeC)
open ArithmeticCore.E.UniformDimensionBounds (importedComparisonConstant importedComparisonConstantDiagonal)
open ArithmeticCore.E (importedAuxiliaryConstant importedConstantM importedConstantC importedDerivativeConstant)
open ArithmeticCore.E (importedConstantZero)
open ArithmeticCore.E renaming
  constantH2 → importedConstantH
open ArithmeticCore (importedPrimitiveElementConstant importedNormFormConstant importedCRel importedBlockSize)
open ArithmeticCore.EffectiveDiophantineBounds2 (importedVojtaConst)
open ArithmeticCore.VojtaJumpTower (importedIteratedJumpAckermannBound)
open ArithmeticCore.Effective.LogCotangent2 (importedExplicitUniformCosetsBound importedExplicitCosetListBound)
open ArithmeticCore.Effective.LogCotangent2 (importedAckermannCosetListBound importedIteratedJumpProperties)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace EffectiveFaltingsCosetsProof

-- Reflexivity identifies the basic definitions shared by the two formulations.
theorem basicDefinitionsAgree :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @importedAlgebraic ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @importedGround ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @importedSpecMap ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @importedValue ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @importedJump ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @importedBounded ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @importedExceptional ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @importedAlgOfSize ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @importedTangent ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @importedSpecialise ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @importedHomogeneous ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @importedInterior ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @importedLogValue ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @importedSized ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @importedCoeffHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Both abelian variety structures carry the same group object and proofs of properness
-- and integrality.
abbrev toImportedAbelianVariety {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    importedAbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev fromImportedAbelianVariety {K : Type} [Field K] (A : importedAbelianVariety K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

-- Transporting the chart data allows the same coordinate hypotheses to be used with
-- either abelian variety structure.
abbrev toImportedCharts {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : importedCharts (K := K) (toImportedAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev fromImportedCharts {K : importedGround} {A : importedAbelianVariety K} {m : ℕ}
    (c : A.importedCharts m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (fromImportedAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self2, c.inf_eq, c.ratio_mul, c.generate⟩

-- The logarithmic forms and their compatibility conditions must be transferred before
-- their group laws can be compared.
abbrev toImportedLogForms {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : importedLogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev toImportedGroupLaw {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : importedGroupLaw (toImportedLogForms ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev fromImportedLogForms {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.linearRelation2, ω.glue⟩

abbrev fromImportedGroupLaw {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (fromImportedLogForms ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

-- Each implication applies the given addition law assertion to the corresponding
-- variety and charts.
theorem additionLawsExistIff :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ importedAdditionLawsExist := by
  constructor
  · intro h K numberFieldInstance A r c
    exact @h K numberFieldInstance (fromImportedAbelianVariety A) r (fromImportedCharts c)
  · intro h K numberFieldInstance A r c
    exact @h K numberFieldInstance (toImportedAbelianVariety A) r (toImportedCharts c)

-- Keeping both bound functions arbitrary makes this equivalence reusable for the
-- explicit and Ackermann estimates.
theorem offCosetsWithIff (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ importedOffCosetsWith a B := by
  constructor
  · intro h g K numberFieldInstance A r c
    exact @h g K numberFieldInstance (fromImportedAbelianVariety A) r (fromImportedCharts c)
  · intro h g K numberFieldInstance A r c
    exact @h g K numberFieldInstance (toImportedAbelianVariety A) r (toImportedCharts c)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
-- Specializing the second bound to the first bound evaluated at the sum matches the
-- explicit estimate.
theorem offCosetsWithSumIff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ importedOffCosetsWith a (growthValue a) :=
  EffectiveFaltingsCosetsProof.offCosetsWithIff a _

-- Converting the forms and the dependent group law together preserves the hypotheses of
-- the uniform coset assertion.
theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ importedCosetsUniform a B := by
  constructor
  · intro h g k fieldInstance arithmeticFieldInstance r ι ι' firstIndexInstance secondIndexInstance ρ hρ ω G
    exact @h g k fieldInstance arithmeticFieldInstance r ι ι' firstIndexInstance secondIndexInstance ρ hρ (fromImportedLogForms ω) (fromImportedGroupLaw G)
  · intro h g k fieldInstance arithmeticFieldInstance r ι ι' firstIndexInstance secondIndexInstance ρ hρ ω G
    exact @h g k fieldInstance arithmeticFieldInstance r ι ι' firstIndexInstance secondIndexInstance ρ hρ (toImportedLogForms ω) (toImportedGroupLaw G)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem cosetsUniformSumIff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ importedCosetsUniform a (growthValue a) :=
  EffectiveFaltingsCosetsProof.uniform a _

-- The coset list assertion requires the same conversions while retaining its additional
-- parameter θ.
theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ importedCosetListWith a B := by
  constructor
  · intro h g k fieldInstance arithmeticFieldInstance θ r ι ι' firstIndexInstance ρ hρ ω G
    exact @h g k fieldInstance arithmeticFieldInstance θ r ι ι' firstIndexInstance ρ hρ (fromImportedLogForms ω) (fromImportedGroupLaw G)
  · intro h g k fieldInstance arithmeticFieldInstance θ r ι ι' firstIndexInstance ρ hρ ω G
    exact @h g k fieldInstance arithmeticFieldInstance θ r ι ι' firstIndexInstance ρ hρ (toImportedLogForms ω) (toImportedGroupLaw G)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ importedCosetListWith a (growthValue a) :=
  EffectiveFaltingsCosetsProof.list a _

-- The component constants are identified first so that the composite bounds can be
-- compared by rewriting.
theorem constantSizeCAgrees : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @importedConstantSizeC := rfl

theorem comparisonConstantAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @importedComparisonConstant := rfl

theorem comparisonConstantDiagonalAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @importedComparisonConstantDiagonal := by
  -- Unfolding the diagonal specialization exposes the comparison constant already
  -- identified.
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal importedComparisonConstantDiagonal
  rw [comparisonConstantAgrees]

theorem auxiliaryConstantAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @importedAuxiliaryConstant := rfl

theorem constantMAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @importedConstantM := rfl

theorem constantCAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @importedConstantC := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC importedConstantC
  rw [constantSizeCAgrees]

theorem constantHAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @importedConstantH := rfl

theorem derivativeConstantAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @importedDerivativeConstant := by
  -- The derivative constant depends on the three previously matched constants H, C and M.
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant importedDerivativeConstant
  rw [constantHAgrees, constantCAgrees, constantMAgrees]

theorem constantZeroAgrees : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @importedConstantZero := by
  -- The derivative, diagonal comparison and auxiliary constants determine the remaining
  -- equality for constantZero.
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero importedConstantZero
  rw [derivativeConstantAgrees, comparisonConstantDiagonalAgrees, auxiliaryConstantAgrees]

theorem primitiveElementConstantAgrees : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @importedPrimitiveElementConstant := rfl

theorem normFormConstantAgrees : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @importedNormFormConstant := rfl

theorem cRelAgrees : @EffectiveFaltingsCosets.Arithmetic.cRel = @importedCRel := rfl

theorem blockSizeAgrees : @EffectiveFaltingsCosets.Arithmetic.blockSize = @importedBlockSize := by
  -- Unfolding the block size exposes its dependence on the relation, norm form and
  -- primitive element constants.
  delta EffectiveFaltingsCosets.Arithmetic.blockSize importedBlockSize
  rw [cRelAgrees, normFormConstantAgrees, primitiveElementConstantAgrees]

theorem jumpAgrees : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @importedJump := rfl

theorem baseBoundAgrees : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @importedBaseBound := rfl

theorem vojtaBoundAgrees : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @importedVojtaBound := by
  -- Matching the jump operation and base bound identifies the effective Vojta bound.
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound importedVojtaBound
  rw [jumpAgrees, baseBoundAgrees]

theorem vojtaConstAgrees : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @importedVojtaConst := by
  -- The Vojta bound, constantZero and block size together determine the final Vojta
  -- constant.
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst importedVojtaConst
  rw [vojtaBoundAgrees, constantZeroAgrees, blockSizeAgrees]

theorem explicitWithVojtaConstIff : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (importedJump^[j] importedVojtaConst)) ∧
      (type_of% @importedIteratedJumpAckermannBound) ∧
      (type_of% @importedAdditionLawsTheorem) ∧
      (type_of% @importedExplicitOffCosetsBound) ∧
      (type_of% @importedExplicitUniformCosetsBound) ∧
      (type_of% @importedExplicitCosetListBound)) := by
  -- Replacing the initial Vojta constant aligns the starting function for every iterated
  -- jump.
  rw [vojtaConstAgrees]
  unfold EffectiveFaltingsCosets.ExplicitWith
  -- The off-coset, uniform coset and coset list estimates use five, four and six jumps
  -- respectively.
  rw [jumpAgrees, additionLawsExistIff, offCosetsWithSumIff (importedJump^[5] importedVojtaConst),
    cosetsUniformSumIff (importedJump^[4] importedVojtaConst), listSum (importedJump^[6] importedVojtaConst)]

theorem ackermannBoundsIff : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @importedAckermannOffCosetsBound) ∧
      (type_of% @importedAckermannCosetListBound)) := by
  -- The general equivalences apply directly to the fixed Ackermann bounds at levels 17
  -- and 18.
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [offCosetsWithIff, list]

-- The chart conversion also transfers the degree conditions on the subgroup and its
-- translate.
theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ importedOffCutCosetsWith a B e := by
  constructor
  · intro h g K numberFieldInstance A r c
    exact @h g K numberFieldInstance (fromImportedAbelianVariety A) r (fromImportedCharts c)
  · intro h g K numberFieldInstance A r c
    exact @h g K numberFieldInstance (toImportedAbelianVariety A) r (toImportedCharts c)

theorem cutOutInWeightIff : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @importedCutOutInWeightTheorem) := by
  -- Unfolding the public assertion exposes the prescribed degree function for the
  -- exceptional cosets.
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [EffectiveFaltingsCosetsProof.cut]

theorem effectiveFaltingsCosetsStatementIff : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (importedJump^[j] importedVojtaConst)) ∧
      (type_of% @importedIteratedJumpAckermannBound) ∧
      (type_of% @importedAdditionLawsTheorem) ∧
      (type_of% @importedExplicitOffCosetsBound) ∧
      (type_of% @importedExplicitUniformCosetsBound) ∧
      (type_of% @importedExplicitCosetListBound)) ∧
      ((type_of% @importedAckermannOffCosetsBound) ∧
      (type_of% @importedAckermannCosetListBound)) ∧
      (type_of% @importedCutOutInWeightTheorem)) :=
  -- Conjunction congruence combines the three equivalences in the order of the public
  -- statement.
  and_congr explicitWithVojtaConstIff (and_congr ackermannBoundsIff cutOutInWeightIff)

theorem explicitVojtaCosetBounds : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  -- The first component of the imported result supplies computability for every iterate
  -- of the jump.
  explicitWithVojtaConstIff.mpr ⟨fun j => (importedIteratedJumpProperties j).1,
    @importedIteratedJumpAckermannBound,
    @importedAdditionLawsTheorem,
    @importedExplicitOffCosetsBound,
    @importedExplicitUniformCosetsBound,
    @importedExplicitCosetListBound⟩

theorem ackermannCosetBounds : EffectiveFaltingsCosets.AckermannBounds :=
  -- The two imported Ackermann estimates establish the off-coset and coset list bounds.
  ackermannBoundsIff.mpr ⟨importedAckermannOffCosetsBound, importedAckermannCosetListBound⟩

theorem exceptionalCosetsCutOutInWeight : EffectiveFaltingsCosets.CutOutInWeight :=
  -- The reverse implication transfers the imported degree estimate to the public
  -- formulation.
  cutOutInWeightIff.mpr importedCutOutInWeightTheorem

theorem effectiveFaltingsCosets : EffectiveFaltingsCosets.Statement :=
  -- The explicit estimates, Ackermann bounds and cut-out degree assertion complete the
  -- three conjuncts.
  ⟨explicitVojtaCosetBounds, ackermannCosetBounds, exceptionalCosetsCutOutInWeight⟩

end EffectiveFaltingsCosetsProof

end

end ReadingEdition.EffectiveFaltingsCosetsAdapter
