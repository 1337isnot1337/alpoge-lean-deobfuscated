/- Reading edition
Combines relative derivative domination and ideal power bounds to lift membership in the
restricted order locus to the ambient order locus.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.D.DerivIdealsRestrictedToClosedSubschemes
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem orderLocus_of_restriction_deriv_bound
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : iteratedDerivIdealSheaf k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, iteratedRelativeDerivIdealSheaf k p ι.ker (m - 1 - l) (K l))
    (hPowerBound22 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ orderLocus (A.comap ι) m) :
    ι.base y ∈ orderLocus A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, iteratedRelativeDerivIdealSheaf k p ι.ker (m - 1 - l) (K l)).support := by
    refine mem_support_bounded_iSup (m - 1)
      (fun l => iteratedRelativeDerivIdealSheaf k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.mem_support_comap_iff).mp
    refine Scheme.IdealSheafData.support_antitone
      (iterated_rel_deriv_comap_le k p ι (K l) (m - 1 - l)) ?_
    have hPowLe : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (hPowerBound22 l hlm)
      rwa [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow] at h1
    have hy2 : y ∈ orderLocus ((K l).comap ι) (m - l) :=
      order_locus_subset_of_pow_le k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm hPowLe hy
    have hEqImage := support_iterated_deriv_eq_order_locus k (ι ≫ p) ((K l).comap ι) hml
    rw [← hEqImage] at hy2
    have hSubEq : m - 1 - l = m - l - 1 := by omega
    rw [hSubEq]
    exact hy2
  rw [← support_iterated_deriv_eq_order_locus k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end SchemeGeometry
