/- Reading edition
Proves that local agreement preserves ideal order and combines this with three geometric
hypotheses to establish the laws for vanishing ideals.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.O.OrderOfIdealInLocalRing
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry.IdentityPullback

noncomputable def vanishingIdealAssignment : ClosedSetIdealAssignment.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem vanishing_ideal_assignment_apply (X : Scheme.{u}) (T : Closeds ↥X) :
    vanishingIdealAssignment X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def GenericNoncomponentOrderOne : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    IsSmoothEffectiveCartierDivisor (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      orderAt (vanishingIdealAssignment D.subscheme T) y = 1

def VanishingIdealSubschemeAgreement : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    IdealsAgreeNear N (vanishingIdealAssignment W T) ((H.subschemeι ≫ U.ι).base x) →
    IdealsAgreeNear ((N.comap U.ι).comap H.subschemeι) (vanishingIdealAssignment H.subscheme S) x

def VanishingIdealOpenRestriction : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (vanishingIdealAssignment W T).comap V.ι = vanishingIdealAssignment V.toScheme S

def OrderInvariantUnderLocalAgreement : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    IdealsAgreeNear I J x → orderAt I x = orderAt J x

private theorem comap_eq_of_open_le {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (hComapEq9 : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hComapEq9]

theorem ideals_agree_near_comap_open (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : IdealsAgreeNear I J (V.ι.base y)) :
    IdealsAgreeNear (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, hComapEq9⟩ := (ideals_agree_near_iff I J (V.ι.base y)).mp h
  refine (ideals_agree_near_iff _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, hComapEq9]

theorem order_comap_open (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    orderAt (I.comap V.ι) y = orderAt I (V.ι.base y) :=
  SchemeGeometry.order_at_comap_open_immersion V.ι I y

theorem order_eq_of_ideals_agree_near : OrderInvariantUnderLocalAgreement.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, hComapEq9⟩ := (ideals_agree_near_iff I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← order_comap_open W U I y, ← order_comap_open W U J y, hComapEq9]

theorem vanishing_ideal_laws_of_four_inputs
    (h1 : GenericNoncomponentOrderOne.{u}) (h2 : VanishingIdealSubschemeAgreement.{u})
    (h3 : VanishingIdealOpenRestriction.{u}) (h4 : OrderInvariantUnderLocalAgreement.{u}) :
    ClosedSetIdealLaws vanishingIdealAssignment.{u} :=
  { comapInf := ideals_agree_near_comap_open
    idealTrans := by
      intro W I J K x hIJ hJK
      obtain ⟨openIJ, hx1, e1⟩ := (ideals_agree_near_iff I J x).mp hIJ
      obtain ⟨openJK, hx2, e2⟩ := (ideals_agree_near_iff J K x).mp hJK
      exact (ideals_agree_near_iff I K x).mpr
        ⟨openIJ ⊓ openJK, ⟨hx1, hx2⟩,
          (comap_eq_of_open_le inf_le_left e1).trans (comap_eq_of_open_le inf_le_right e2)⟩
    comap_mul := fun W X f I J => Scheme.IdealSheafData.comap_mul I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    closedEmbedding := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    openEmbedding := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    isOpenOpens := fun W U => U.2
    order_at_comap_smooth := order_comap_open
    supportInf := h4
    supportProp := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    supportIff := fun W I h => (support_contains_no_component_iff I).mp h
    vanishingSupport := fun W T => by simp [vanishingIdealAssignment]
    top_mul := fun W I => by simp
    restrictIdeal := h2
    restrictClosed := h3 }

theorem vanishing_ideal_laws
    (h1 : GenericNoncomponentOrderOne.{u}) (h2 : VanishingIdealSubschemeAgreement.{u})
    (h3 : VanishingIdealOpenRestriction.{u}) :
    ClosedSetIdealLaws vanishingIdealAssignment.{u} :=
  vanishing_ideal_laws_of_four_inputs h1 h2 h3 order_eq_of_ideals_agree_near

end SchemeGeometry.IdentityPullback
