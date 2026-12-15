/- Reading edition
Defines when a plane curve point realizes a marked model through shifted coefficients,
states the auxiliary steps about separability, families, fibers and rescaling, and derives
the tower statement from them.
-/

import P.GeometricBounds.M.MarkedFiltrationHeightBoundFramework
import P.GeometricBounds.M.MarkedPlaneFamiliesAndLogGrowth
import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration IsMonicPole)
open LaurentBasics (residualTerm HasGapCount IsNormalization IsPolyBasis periodPoints2 IsPlaneModel2 shift conductorSupport IsRegularFamily)

def IsShiftPresentation {g n k d : ℕ} (M : PointedFiltration ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : MarkedPlanePresentation k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.toSaturatedFiltration k a → f.1 = shift M.toSaturatedFiltration (k + 1) a' → IsPlaneModel2 φ f u.1) ∧
    ∀ i, u.2 i = (nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration k a), nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration (k + 1) a'))

def SeparabilityPolynomialExists : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (BelowDiagonalPairs k)) ℤ, ∀ (d : ℕ) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def UniformPresentationFamily : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → PointedFiltration ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).IsStandard ∧ (M p).order_nonpos_and_gap_encard_eq = G) → (∀ q, (fun p => (M p).coordinate9 q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → MarkedPlanePresentation k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, IsShiftPresentation (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).Good) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def QuotientRankAndRamification : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), IsPolyBasis φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (periodPoints2 φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def SeparatingFiberParameter : Prop := ∀ (g k : ℕ) (C : SaturatedFiltration ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.IsStandard →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → IsMonicPole (k + 1) f.1 →
    ∃ φ : C.ring, IsMonicPole k φ.1 ∧ k ≤ (periodPoints2 φ (x φ)).ncard ∧ InjOn (fun y => y f) (periodPoints2 φ (x φ))

def IsVanishingSet : Prop := ∀ (g k : ℕ) (C : SaturatedFiltration ℂ g), C.IsStandard → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), IsNormalization C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (conductorSupport C.ring B ∪ Z)

def GenericPresentationProperties : Prop := ∀ (g n k d : ℕ) (M : PointedFiltration ℂ g n) (a' : Fin (k + 1) → ℂ), M.IsStandard → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : MarkedPlanePresentation k d n),
    MvPolynomial.eval a Q ≠ 0 → IsShiftPresentation M a a' u → u.ImportedGeneralCase ∧ (u.MatchedGenerated ↔ M.IsAdmissible4) ∧ (M.IsAdmissible4 → u.Good)

def ExceptionalFiberForcesError : Prop := ∀ (g n k d : ℕ) (M : ℂ → PointedFiltration ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).IsStandard →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → MarkedPlanePresentation k d n), MvPolynomial.eval a Q ≠ 0 →
    IsRegularFamily (fun s => (M s).toSaturatedFiltration) a (fun s => (u s).1) → IsShiftPresentation (M 0) a 0 (u 0) → MarkedPlanePresentation.HasSeparatedExceptionalFiber u → (M 0).errorSubspace

def ScalingCompatibility : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : MarkedPlanePresentation k d n), 0 < k → ((u.scale_transfer_props κ).MatchedGenerated ↔ u.MatchedGenerated) ∧
  ((u.scale_transfer_props κ).Good ↔ u.Good) ∧ ∀ (g : ℕ) (M M' : PointedFiltration ℂ g n) Φ a a' b b', 2 * g ≤ k → M.IsStandard → M'.IsStandard →
    M.EquivariantBasisChanges M' κ⁻¹ Φ → (M.IsAdmissible4 ↔ M'.IsAdmissible4) ∧ (Φ (shift M.toSaturatedFiltration k a) = (κ : ℂ) ^ k • shift M'.toSaturatedFiltration k b →
      Φ (shift M.toSaturatedFiltration (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.toSaturatedFiltration (k + 1) b' → IsShiftPresentation M' b b' u →
        IsShiftPresentation M a a' (u.scale_transfer_props κ))

def HasUniversalOppositesForFixedPoints : Prop := ∀ (g n k d : ℕ) (M : ℂ → PointedFiltration ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).coordinate9 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).order_nonpos_and_gap_encard_eq = (M 0).order_nonpos_and_gap_encard_eq ∧ (M s).IsStandard) → ¬ (M 0).errorSubspace →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).IsAdmissible4 ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → MarkedPlanePresentation k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).ImportedGeneralCase ∧ ¬ MarkedPlanePresentation.HasSeparatedExceptionalFiber u ∧ ((u 0).MatchedGenerated ↔ (M 0).IsAdmissible4) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      IsShiftPresentation (M s) a 0 (u s) ∧ (u s).Good ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def RescaledLimitPresentation : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → PointedFiltration ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → MarkedPlanePresentation k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → importedIsModel M N e M' → ¬ (M' 0).errorSubspace →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).IsStandard ∧ IsShiftPresentation (M s) a a' (y s) ∧ (y s).Good ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, MarkedPlanePresentation.importedIsModel y N (-e) u ∧ ((u 0).MatchedGenerated ↔ (M' 0).IsAdmissible4)

def IntegralGenericShiftExists : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : PointedFiltration R g n), M.IsStandard → M.IsGeometricallyNormal → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : MarkedPlanePresentation k d n), ρ h ≠ 0 →
    IsShiftPresentation (M.map ρ) (fun j => a j) (fun j => a' j) u → u.Good ∧ Function.Injective fun i => (u.2 i).2

structure FieldArithmeticInputs : Prop where
  coordinateData3 : LaurentBasics.StandardFiltrationSpan
  coordinates3 : LaurentBasics.GenusGapProperties
  equationData : LaurentBasics.PlaneEquationFacts
  equations2 : LaurentBasics.DiscriminantFacts
  leadingTerms : LaurentBasics.UniformPlanePresentation
  familySpan : LaurentBasics.FamilyPresentationRegular
  selection5 : LaurentBasics.ScalingCompatible
  coordinateEquations : LaurentBasics.LocalBranchSeparation
  coordinateRelations : LaurentBasics.MatchedIffNormal
  avoid : LaurentBasics.TranscendenceAvoidance
  nondegeneracy : LaurentBasics.MildFiberParameterExists
  exists_dualising_not_nodal : LaurentBasics.MonomialLiftOfResiduePowers
  hBoxAux4 : Genus2.PowerConditionProperties
  points : PointEvaluationProperties2

def UniformFamilyStep : Prop := FieldArithmeticInputs → SeparabilityPolynomialExists → UniformPresentationFamily

def SeparatingFiberStep : Prop := FieldArithmeticInputs → QuotientRankAndRamification → SeparatingFiberParameter

def StepBoundImplication : Prop := FieldArithmeticInputs → IsVanishingSet

def GenericPresentationStep : Prop := FieldArithmeticInputs → UniformPresentationFamily → SeparatingFiberParameter → IsVanishingSet → GenericPresentationProperties

def ExceptionalFiberStep : Prop := FieldArithmeticInputs → IsVanishingSet → ExceptionalFiberForcesError

def WittFrameStatement : Prop := FieldArithmeticInputs → ScalingCompatibility

def UniversalOppositesStep : Prop := FieldArithmeticInputs → UniformPresentationFamily → IsVanishingSet → GenericPresentationProperties → ExceptionalFiberForcesError → HasUniversalOppositesForFixedPoints

def RescaledLimitStep : Prop := FieldArithmeticInputs → UniformPresentationFamily → ScalingCompatibility → HasUniversalOppositesForFixedPoints → RescaledLimitPresentation

def IntegralShiftStep : Prop := FieldArithmeticInputs → SeparabilityPolynomialExists → UniformPresentationFamily → IsVanishingSet → GenericPresentationProperties → IntegralGenericShiftExists

def TowerStep : Prop := BoxEstimates → DiscAndPullbackCompatibility → FieldArithmeticInputs → UniformPresentationFamily → RescaledLimitPresentation → IntegralGenericShiftExists → MarkedModelGrowthToTower → TowerFromMarkedModelGrowth

structure AuxiliaryParameterEstimates : Prop where
  certificate : SeparabilityPolynomialExists
  modelData6 : QuotientRankAndRamification
  coordinateData2 : UniformFamilyStep
  relationData : SeparatingFiberStep
  frameData6 : StepBoundImplication
  coordinateCompatibility : GenericPresentationStep
  relationTransport : ExceptionalFiberStep
  transport : WittFrameStatement
  central : UniversalOppositesStep
  spanCompatibility : RescaledLimitStep
  equationCompatibility : IntegralShiftStep
  tower_existence : TowerStep

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (l : BoxEstimates) (a : DiscAndPullbackCompatibility) (e : FieldArithmeticInputs) (t : MarkedModelGrowthToTower) :
    TowerFromMarkedModelGrowth := by
  have coordinateData2 := s.coordinateData2 e s.certificate
  have relationData := s.relationData e s.modelData6
  have frameData6 := s.frameData6 e
  have coordinateCompatibility := s.coordinateCompatibility e coordinateData2 relationData frameData6
  have relationTransport := s.relationTransport e frameData6
  have transport := s.transport e
  have central := s.central e coordinateData2 frameData6 coordinateCompatibility relationTransport
  have spanCompatibility := s.spanCompatibility e coordinateData2 transport central
  have equationCompatibility := s.equationCompatibility e s.certificate coordinateData2 frameData6 coordinateCompatibility
  have tower_existence := s.tower_existence l a e coordinateData2 spanCompatibility equationCompatibility t
  exact tower_existence

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
