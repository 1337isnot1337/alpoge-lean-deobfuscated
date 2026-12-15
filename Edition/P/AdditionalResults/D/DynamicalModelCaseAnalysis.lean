/- Reading edition
Splits split models of iterate images into algebraically dependent and independent cases,
stating each case's consequence and assembling these with density hypotheses into a final
dynamical conclusion.
-/

import P.AdditionalResults.P.PeriodicContainmentFromDenseDynamics
import P.AdditionalResults.B.BottomToTopSaturation
import P.AdditionalResults.T.TwistedGreenCurrentsAndSmallHeights

set_option autoImplicit false
noncomputable section
namespace Bound2.P
open MvPolynomial BoundContext Coordinates4 Bound2.W
def ForAllGenericSplitModels (P : ∀ {N d : ℕ}, ProjectiveEndomorphism ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : DynamicalFieldData, W.V → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y W O a b x, 2 ≤ d → IsConeVariety Y → dim Y ≤ N →
  A.IsSplitModelOfIterateImage f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def DependentModelImpliesExceptional : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y W O a b x, 2 ≤ d → IsConeVariety Y → A.IsSplitModelOfIterateImage f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.EventuallyInProperPeriodicVariety Y
def IndependentModelNormalizedCase : Prop := ForAllGenericSplitModels fun f _ W _ => f.HasNoSplitting → IsInvarianceSaturated (⊥ : W.F) ⊤
def IndependentModelSecondCase : Prop := ForAllGenericSplitModels fun f _ W _ => f.HasUnequalPullbackMultiplicities → IsCompatibleWithAllModels (⊥ : W.F) ⊤
def IndependentModelNotSaturated : Prop := ForAllGenericSplitModels fun _ _ W O => ¬ IsSaturated2 O (⊥ : W.F) ⊤
def DenseSpecialisationsImplyDenseSmallPoints : Prop := ∀ (A : Bound2.A.HeightStructureWithFiniteness) N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → IsDenseIn f.preperiodicPoints Y → Bound2.A.hasDenseSmallPoints A f Y

theorem periodic_containment_of_model_cases (m : BottomTopSaturated) (ex : A.ExistsNormalizedNumberFieldHeight) (wl : A.ExistsSplitModelOfIterateImage) (wo : A.DenseSmallHeightImpliesModelSmall) (tr : DependentModelImpliesExceptional) (hFirstCase4 : IndependentModelNormalizedCase) (hSecondCase2 : IndependentModelSecondCase) (st : IndependentModelNotSaturated) (scaleChain : DenseSpecialisationsImplyDenseSmallPoints) : PeriodicContainmentCriterion := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (scaleChain A N d f Y hd y D) w)
    (hFirstCase4 N d f Y W O a b x hd y n w g p) (hSecondCase2 N d f Y W O a b x hd y n w g u))

end Bound2.P
