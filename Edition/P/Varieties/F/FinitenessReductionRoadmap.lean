/- Reading edition
Defines the computable height, conductor, discriminant, automorphism and field-count
statements of the argument, packages the implications between them in one structure, and
assembles them into the general case.
-/

import P.Varieties.G.GeneralCaseFinitenessStatement
import P.Varieties.F.FlaggedBoxBoundAssembly
import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.H.HeightIngredientInterfaces

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C ProjectiveVarieties2.K.GeneralPosition2

namespace ProjectiveVarieties2.L

def projectionHeightBound : Prop := HasComputableWitness fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → Poly2 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → IsGeneralTypeSystem n d G →
  HasBoundedProjection n k (quarterMin φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    HasBoundedHeightRelation n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (hom_isSaturated (gen G))

def conductorHeightBound2 : Prop := HasComputableWitness fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → Poly2 N K),
  N + d + s ≤ σ → 0 < M → importedIsModel n d 0 0 (hom_isSaturated (gen G)) → IsGeneralTypeSystem n d G → (IsAdapted M fun O => hasIntegralModel (N - (n + 1)) O G) →
    HasBoundedHeightRelation n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (hom_isSaturated (gen G))

def uniformOverPrimeSets (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := HasComputableWitness fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def goodReductionHeightBound : Prop := uniformOverPrimeSets fun c N n d K _ _ S => ∀ I : Ideal (Poly2 N K), BirationalCase2.IsAdmissibleVariety n d S I →
  HasBoundedHeightRelation n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 S) I

def birationalClassesFinite : Prop := uniformOverPrimeSets fun c N n d K _ _ S => ∃ T : Finset (Ideal (Poly2 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 S) ∧ ∀ I, BirationalCase2.IsAdmissibleVariety n d S I →
    ∃ J ∈ T, BirationalCase2.IsAdmissibleVariety n d S J ∧ BirationalCase2.Birational2 (AlgebraicClosure K) I J

def automorphismCountBound2 : Prop := uniformOverPrimeSets fun c N n d K _ _ S => ∀ (I : Ideal (Poly2 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase2.IsAdmissibleVariety n d S I →
  BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def unramifiedDiscriminantBound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, ActsTriviallyOnResidueField O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def boundedFieldExtensionCount : Prop := HasComputableWitness fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, IsFixedByInertiaOver {(M : K)⁻¹} y) → L ∈ T

def BoundedComponentCount : Prop := uniformOverPrimeSets fun c N n d K _ _ S => ∃ T : Finset (Ideal (Poly2 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 S) ∧ ∀ I, BirationalCase2.IsAdmissibleVariety n d S I →
    ∃ J ∈ T, BirationalCase2.Birational2 K I J

structure RoadmapSteps : Prop where
  primaryStep : CoreFoundations → projectionHeightBound
  jacobianStep : CoreFoundations → GeneralTypeYieldsSections → PrimeIffPrimeToDegree → JacobianParameterHeightBound → projectionHeightBound → IntegralModelWitnesses → UniformlyBounded2 GeneralPositionStatement → conductorHeightBound2
  liftStep2 : CoreFoundations → conductorHeightBound2 → NormalizedIntegralGenerators → goodReductionHeightBound
  descentStep : CoreFoundations → goodReductionHeightBound → birationalClassesFinite
  countStep : CoreFoundations → automorphismCountBound2
  galoisDiscBound : CoreFoundations → unramifiedDiscriminantBound
  factorialBound2 : CoreFoundations → unramifiedDiscriminantBound → boundedFieldExtensionCount
  countP : CoreFoundations → birationalClassesFinite → automorphismCountBound2 → boundedFieldExtensionCount → FamilyCountByFields → BoundedComponentCount
  importedLogarithmicGeneralBound : CoreFoundations → goodReductionHeightBound → BoundedComponentCount → F.GoodReductionAwayFromS → G.LocalRingInclusion → G.SurfaceLocalRingInclusion → G.CanonicalImpliesGeneral → G.BirationalRepresentativeSelection → GeneralCaseStatement.ImportedGeneralCase

theorem general_case_of_all_inputs (o : CoreFoundations) (f : SearchFoundations) (c : ProofRoadmap) (q : RoadmapSteps) (equation4 : E.ComputableFormRepresentationBound) (fb : IntegralLogTensorExpansion) (hFrameIntegrality : K.RationalFrameIntegrality)
    (hJacobianData : JacobianDataOfFrames) (ch : JacobianParameterHeightBound) : F.GoodReductionAwayFromS → G.LocalRingInclusion → G.SurfaceLocalRingInclusion → G.CanonicalImpliesGeneral → G.BirationalRepresentativeSelection → GeneralCaseStatement.ImportedGeneralCase :=
  have ga := c.gauge o
  have sz := q.liftStep2 o (q.jacobianStep o (c.asympLift o ga (c.foundation o)) (c.baseTheory o) ch (q.primaryStep o) (c.auxFinite o)
    (equation4 _ (generalPosition_of_inputs2 f (c.branchA f) (c.branchC f)) (all o fb (c.asympRestrict o ga) (c.baseTheory o) hFrameIntegrality hJacobianData (c.auxSize o) (c.auxFinite o))))
    (c.joint o)
  q.importedLogarithmicGeneralBound o sz (q.countP o (q.descentStep o sz) (q.countStep o) (q.factorialBound2 o (q.galoisDiscBound o)) (c.explicitBound o))

end ProjectiveVarieties2.L
