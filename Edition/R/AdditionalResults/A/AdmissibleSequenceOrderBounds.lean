/- Reading edition
Shows that every stage of a marked admissible blowup sequence remains smooth and preserves
the initial multiplicity bound on the controlled ideal.
-/

import Mathlib
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.E.ExceptionalPowerQuotientOrderBound
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem locally_noetherian_of_smooth_over_field (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem smooth_and_controlled_order_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (hd : d.MarkedAdmissible p I m E) (hI : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), orderAt (d.controlledIdeal I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [BlowupSequenceData.proj_zero3]
        infer_instance
      · intro x
        rw [BlowupSequenceData.controlledIdeal_zero, order_at_comap_open_immersion]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨hSmoothProj, hInductionAux4⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := hSmoothProj
      have hπ : isBlowup (d.map s) (d.center s) := d.stepSpec s hs'
      have hCenterNc : CenterHasNormalCrossings (d.proj s ≫ p) (d.center s) (d.boundaryList2 E s) := hd.component_union_has_normal_crossings s hs'
      have hSmoothNext : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [BlowupSequenceData.proj_succ, Category.assoc]
        exact smooth_blowup_of_normal_crossings hCenterNc hπ
      refine ⟨hSmoothNext, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := hSmoothNext
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        locally_noetherian_of_smooth_over_field k (d.proj (s + 1) ≫ p)
      have hControlledLePow : d.controlledIdeal I m s ≤ (d.center s) ^ m :=
        le_center_pow_of_order_locus (d.proj s ≫ p) (d.center s) (d.controlledIdeal I m s) (d.boundaryList2 E s)
          hCenterNc m (hd.stepValid s hs')
      have hControlledStep : d.controlledIdeal I m (s + 1)
          = exceptionalPowerQuotient (d.map s) (d.center s) (d.controlledIdeal I m s) m hπ hControlledLePow :=
        eq_exceptional_power_quotient (d.map s) (d.center s) (d.controlledIdeal I m s) m hπ hControlledLePow
          (d.controlledIdeal I m (s + 1)) (d.exceptional_pow_mul_controlledIdeal_succ I m s (hd.factorization2 s hs'))
      intro x
      rw [hControlledStep]
      exact quotient_order_le_of_global_bound k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.boundaryList2 E s) hCenterNc hπ (d.controlledIdeal I m s) m hControlledLePow hInductionAux4 x

theorem controlled_order_le_of_admissible (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (hd : d.MarkedAdmissible p I m E) (hI : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    orderAt (d.controlledIdeal I m t) x ≤ (m : ℕ∞) :=
  (smooth_and_controlled_order_le k p I m E d hd hI t ht).2 x

end SchemeGeometry
