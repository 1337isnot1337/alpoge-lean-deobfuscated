/- Reading edition
Shows that vanishing ideals of closed subsets satisfy locality and smooth center axioms,
including that order equals one along smooth irreducible centers containing no component,
and stability under open immersions.
-/

import Mathlib
import R.AdditionalResults.S.SmoothCartierDivisorOpenRestriction
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.C.CenterConditionPointSeparation
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.V.VanishingIdealRestrictionAndOrder
import R.AdditionalResults.V.VanishingIdealLocalAgreementLaws
import R.AdditionalResults.G.GenericVanishingIdealOrder
import R.AdditionalResults.O.OpenRestrictionOfCenterCertificates
import R.AdditionalResults.I.InductiveCenterConditions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace IdentityPullback

theorem vanishing_ideal_open_restrict : VanishingIdealOpenRestriction.{u} := by
  intro W T U T' hT'
  simp only [vanishing_ideal_assignment_apply]
  exact vanishing_ideal_comap_open_immersion U.ι T T' hT'

theorem vanishing_ideal_is_local : ClosedSetIdealLaws (vanishingIdealAssignment.{u}) :=
  vanishing_ideal_laws cartier_generic_vanishing_order_one local_agreement_on_subscheme vanishing_ideal_open_restrict

private theorem order_vanishing_ideal_eq_one :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((vanishingIdealAssignment W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), SchemeGeometry.orderAt (vanishingIdealAssignment W T) x = 1 := by
  intro k _ _ W p hp T hirr hTVanish hcomp x hx
  rw [vanishing_ideal_assignment_apply] at hTVanish ⊢
  exact order_vanishing_at_generic_eq_one p hp T hirr hTVanish hcomp x hx

private theorem smooth_open_restrict_comp :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem smooth_center_restrict_divisor :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsSmoothEffectiveCartierDivisor (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((vanishingIdealAssignment W T).subschemeι ≫ p) →
        Smooth ((vanishingIdealAssignment H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS hSVanish hT
  rw [vanishing_ideal_assignment_apply] at hT ⊢
  exact smooth_vanishing_on_cartier_divisor p U H hH T S hS hSVanish hT

private theorem smooth_center_restrict_open :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((vanishingIdealAssignment W T).subschemeι ≫ p) →
      Smooth ((vanishingIdealAssignment U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [vanishing_ideal_assignment_apply] at hT ⊢
  exact smooth_subscheme_of_ideal_eq (U.ι ≫ p)
    (vanishing_ideal_comap_open_immersion U.ι T S hS).symm
    (smooth_subscheme_comap_open U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem vanishing_ideal_smooth_center_axioms : VanishingIdealGeometry (vanishingIdealAssignment.{u}) where
  supportProp := order_vanishing_ideal_eq_one
  schemeProperty := smooth_open_restrict_comp
  schemeCondition := smooth_center_restrict_divisor
  schemeConclusion := smooth_center_restrict_open

theorem vanishing_ideal_center_condition {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) :
    centerPointSeparation (vanishingIdealAssignment.{u}) W p I m Mem Z :=
  point_separation_of_center_condition vanishing_ideal_is_local vanishing_ideal_smooth_center_axioms h

end IdentityPullback

theorem open_immersion_compat_axioms (k : Type u) [Field k] : OpenImmersionCompatibility.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J hJSpec
    have : IsOpenImmersion f := hf
    exact SupportContainsNoComponent.comap_of_open_immersion hJSpec f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact IdentityPullback.subscheme_map_isOpenImmersion f D (comapSubschemeMap f D) (comap_subscheme_comm f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact IdentityPullback.smooth_cartier_comap_open_immersion f p D hD

theorem CenterCondition.comap_open_immersion {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    CenterCondition V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.comap_of_open_immersion (open_immersion_compat_axioms k) f

end SchemeGeometry

end
