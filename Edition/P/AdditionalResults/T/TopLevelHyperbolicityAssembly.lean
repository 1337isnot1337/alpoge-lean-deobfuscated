/- Reading edition
Defines hyperbolicity data from height bounds and a field-transport condition, and
assembles all saturation, maximality and elimination inputs into the final pair of main
statements.
-/

import P.AdditionalResults.D.DerivationFramesAndAnalyticRealizations
import P.AdditionalResults.T.ThetaEmbeddingHeightStatements

set_option autoImplicit false
noncomputable section
namespace Bound2.W
open MvPolynomial BoundContext Coordinates4

def StandardHomogeneousModelExists (H : FieldPredicate3) : Prop := ∀ (W : DynamicalFieldData) (K : W.F), H W K → ∃ (M b : ℕ) (θ : ProjectiveEndomorphism ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : AbelianUniformization θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.AuxiliaryBounds U ∧ algebraicClosureOfSet (embed2 c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def toHeightFunction2 (A : A.HeightStructureWithFiniteness) : HeightFunction := fun _ _ x => A.h x
def ConjugateFieldTransport (H : FieldPredicate3) : Prop := ∀ (W : DynamicalFieldData) (T : W.F) (τ : ℂ ≃+* ℂ), IsClosedInvariantField T → ∃ (W' : DynamicalFieldData) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (IsClosedInvariantField K ↔ IsClosedInvariantField K') ∧ transcendenceDegree K = transcendenceDegree K' ∧ (H W K ↔ H W' K') ∧ (IsClosedInvariantField K₁ → (IsCompatibleWithAllModels K K₁ ↔ IsCompatibleWithAllModels K' K₁') ∧ (IsMonomialExtension K K₁ ↔ IsMonomialExtension K' K₁')) ∧ ∀ O, HasDenseRange O →
      HasDenseRange (W := W') (O.comap e) ∧ (IsClosedInvariantField K → ∀ j, HasCenterDimension O K j ↔ HasCenterDimension (O.comap e) K' j) ∧ ∀ A A' : Bound2.A.HeightStructureWithFiniteness, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        IsAdmissible18 (toHeightFunction2 A) O → IsAdmissible18 (W := W') (toHeightFunction2 A') (O.comap e)
def FinalReductionFromSaturation (H : FieldPredicate3) : Prop := (∀ A n, SaturationAtDegree H (toHeightFunction2 A) n) → MaximalPropertySubfieldExists H → StandardHomogeneousModelExists H → A.DenseSmallPointsImplySpecialCorrespondence

theorem top (H : FieldPredicate3) (periodLattice5 : FieldAndCenterDimensionProperties) (hGrading4 : MaximalPropertySubfieldExists H) (slotDegree : PropertyStableUnderControlledStep H) (g : InvariantStructureCriterion H) (hChartPullback : ∀ A, SaturationDescentForMonomialTower (toHeightFunction2 A)) (hBoundedSpec2 : ∀ A, SaturationDescentForMonomialExtension H (toHeightFunction2 A))
    (hRegular42 : ∀ A, CounterexampleYieldsFiltrationData H (toHeightFunction2 A)) (heightElim : HeightElimination) (e : BoundaryOrNontrivialSymmetry) (galoisCoords2 : InvariantDirectionRigidity) (descentInput2 : ObstructionOfFullJetSpace) (closingInput : BoxFamilyObstruction) (u : StandardHomogeneousModelExists H) (hCorrespondence : FinalReductionFromSaturation H)
    (hExists30 : A.ExistsNormalizedNumberFieldHeight) (hh : A.CanonicalHeightAndIterateProperties) (hDense9 : A.DensePreperiodicFromCondition) (t : A.uniformFromCore) : UnconditionalVariant ∧ UnconditionalStatement :=
  t hExists30 hh (hCorrespondence (fun A => reduction_main H _ periodLattice5 hGrading4 slotDegree g (saturation_obstruction_of_auxiliary_results (hRegular42 A) heightElim e galoisCoords2 descentInput2 closingInput) (hChartPullback A) (hBoundedSpec2 A)) hGrading4 u) hDense9

end Bound2.W
