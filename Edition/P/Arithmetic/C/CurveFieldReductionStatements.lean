/- Reading edition
Defines the propositions for a curve function field program, including genus bounds via
frame degrees, descent of frame degrees, pairing nondegeneracy after scalar extension, and
the reduction steps linking them.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.A.AutomorphismInvariantSubfield

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField curve2

def GenusFrameDegreeBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), IsPairingNondegenerate X →
  genus2 k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def FrameDegreeDescent : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def PairingNondegenerateAfterExtension : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j → ∀ X : Frame Ω' F', IsPairingNondegenerate X

def ScalarDescentAndLinearIndependence : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  (∀ c, algebraMap Ω F c ∈ semilinearFixedField Ω F ↔ c ∈ fieldOfModuli Ω F) ∧ Submodule.span Ω (semilinearFixedField Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ semilinearFixedField Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ fieldOfModuli Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def HasBoundedFibers : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : semilinearFixedField Ω F →+* K),
    (∀ (c : Ω) (f : semilinearFixedField Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : semilinearFixedField Ω F, j f.1 = p f

def ExistsTranscendentalOfBoundedDegree : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∃ t ∈ semilinearFixedField Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def GenusBoundedByGoodFamilyDegree : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], IsPointedModuliField Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    FunctionFieldBase L t → ∀ (N : FiniteIntermediateField L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def GoodFamilyLowDegreeGenerator : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], IsPointedModuliField Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure GaloisBasis : Prop where
  saturated_of_lift_base : FunctionFieldInputs
  pairing : DerivationLiftProperty
  derive : ChartDerivationReduction
  extend9 : CurveBaseChangeExists
  ext : ScalarExtensionPackage
  fixedFinset : FiniteSupportForElementLifts
  bounds11 : RigidConstantsTransport
  labelSymmetry : IsPullbackBy
  square : BaseChangeData
  hTrivialAut : AutomorphismsTrivialHighGenus
  descend : TransferOfFixingModuliField
  galoisCorr : IntermediateFieldFGAndFixed

def GenusFrameBoundStep : Prop := GaloisBasis → GenusFrameDegreeBound
def FrameDegreeDescentStep : Prop := GaloisBasis → FrameDegreeDescent
def NondegenerateExtensionStep : Prop := GaloisBasis → PairingNondegenerateAfterExtension
def ScalarDescentOfInputs : Prop := GaloisBasis → PairingNondegenerateAfterExtension → ScalarDescentAndLinearIndependence
def BoundedFibersOfScalarDescent : Prop := GaloisBasis → ScalarDescentAndLinearIndependence → HasBoundedFibers
def BoundedDegreeOfScalarDescent : Prop := GaloisBasis → PairingNondegenerateAfterExtension → ScalarDescentAndLinearIndependence → ExistsTranscendentalOfBoundedDegree
def GoodFamilyGenusStep : Prop := GaloisBasis → IntegralityCriterion → GenusFrameDegreeBound → FrameDegreeDescent → PairingNondegenerateAfterExtension → ScalarDescentAndLinearIndependence → HasBoundedFibers → GenusBoundedByGoodFamilyDegree
def LowDegreeGeneratorStep : Prop := GaloisBasis → ScalarDescentAndLinearIndependence → ExistsTranscendentalOfBoundedDegree → GoodFamilyLowDegreeGenerator
def GrowthOfScalarDescent : Prop := GaloisBasis → PairingNondegenerateAfterExtension → ScalarDescentAndLinearIndependence → GenericCurveDescent

end ArithmeticCore.ValuedFunctionFields.Slope3
