/- Reading edition
Bounds relative derivative ideal sheaves of arbitrary sums by sums of derivatives and
applies these bounds to transformed ideals under blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.B.BlowupTransformsOfIteratedDerivatives
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.R.RelativeDerivativeIdealsAndBlowups
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private noncomputable def pointwiseIdealSup {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem pointwiseIdealSup_ideal {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (pointwiseIdealSup J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem ideal_iSup_le_iSup_ideal {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ pointwiseIdealSup J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [pointwiseIdealSup_ideal J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [pointwiseIdealSup_ideal J U] at h2

private theorem idealSheaf_mul_mono_right {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem relativeDerivIdealSheaf_iSup_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    relativeDerivIdealSheaf k p P (⨆ i, J i) ≤ ⨆ i, relativeDerivIdealSheaf k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@logDerivIdeal_monotone k _ _ _ (sectionsAlgebra4 k p U.1) (P.ideal U) _ _
    (ideal_iSup_le_iSup_ideal J U)) ?_
  refine le_trans (@logDerivIdeal_iSup_le k _ _ _ (sectionsAlgebra4 k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => relativeDerivIdealSheaf k p P (J i')) i) U

theorem iterated_relative_deriv_iSup_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P r (⨆ i, J i) ≤ ⨆ i, iteratedRelativeDerivIdealSheaf k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : iteratedRelativeDerivIdealSheaf k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, relativeDerivIdealSheaf k p P (iteratedRelativeDerivIdealSheaf k p P r (J i)) := by
        rw [iterated_relative_deriv_sheaf_succ]
        exact le_trans (relative_deriv_ideal_sheaf_monotone k p P ih)
          (relativeDerivIdealSheaf_iSup_le k p P
            (fun i => iteratedRelativeDerivIdealSheaf k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (iterated_relative_deriv_sheaf_succ k p P r (J i)).symm

theorem iterated_relative_deriv_bdd_iSup_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, iteratedRelativeDerivIdealSheaf k p P r (J l) := by
  refine le_trans (iterated_relative_deriv_iSup_le k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (iterated_relative_deriv_iSup_le k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem relative_deriv_bound_after_blowup
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      iteratedDerivIdealSheaf k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, iteratedRelativeDerivIdealSheaf k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, exceptionalIdeal π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    iteratedDerivIdealSheaf k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (K' l) := by
  have hCompSmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  show iteratedDerivIdealSheaf k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (K' l)
  have hEffCartier : isEffectiveCartierIdeal (exceptionalIdeal π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, iteratedDerivIdealSheaf k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    iterated_deriv_le_center_pow k p Z (K 0) (H :: E) hNormalCrossings2 m hK0 l
  obtain ⟨L, hLevel7⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      exceptionalIdeal π Z ^ (m - l) * L l = (iteratedDerivIdealSheaf k p l (K 0)).comap π :=
    ⟨fun l => exceptionalPowerQuotient π Z (iteratedDerivIdealSheaf k p l (K 0)) (m - l) hπ (hA l),
      fun l => exceptional_pow_mul_quotient π Z (iteratedDerivIdealSheaf k p l (K 0)) (m - l) hπ (hA l)⟩
  have hL0Eq : L 0 = K' 0 := by
    refine isEffectiveCartierIdeal.mul_left_cancel2 (hEffCartier.pow (m - 0)) ?_
    rw [hLevel7 0, hK' 0 (Nat.zero_le m), iteratedDerivIdealSheaf_zero]
  have hLLe : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (iteratedRelativeDerivIdealSheaf k p H (l - j) (K j)).comap π ≤
        exceptionalIdeal π Z ^ (m - l) *
          iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := relative_deriv_blowup k p π Z H E hNormalCrossings2 hLeCenter hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = exceptionalPowerQuotient π Z (K j) (m - j) hπ (hK j hjm) :=
        eq_exceptional_power_quotient π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have hSubEq : m - j - (l - j) = m - l := by omega
      rw [h4, ← hSubEq]
      exact h3
    refine isEffectiveCartierIdeal.le_of_mul_le_mul_left4 (hEffCartier.pow (m - l)) ?_
    rw [hLevel7 l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (comap_bounded_iSup π l
      (fun j => iteratedRelativeDerivIdealSheaf k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (idealSheaf_mul_mono_right _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have hAux := iterated_deriv_transform_on_blowup
    k p π Z H E hNormalCrossings2 hLeCenter hπ (K 0) m L (fun l _ => hLevel7 l) n hn.le
  rw [hL0Eq] at hAux
  refine le_trans hAux (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (iterated_relative_deriv_sheaf_mono k (π ≫ p) (strictTransformIdeal π Z H) (n - l)
    (hLLe l hl)) ?_
  refine le_trans (iterated_relative_deriv_bdd_iSup_le k (π ≫ p) (strictTransformIdeal π Z H)
    (n - l) l
    (fun j => iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← iterated_relative_deriv_sheaf_add]
  have hSubAdd : n - l + (l - j) = n - j := by omega
  rw [hSubAdd]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end SchemeGeometry
