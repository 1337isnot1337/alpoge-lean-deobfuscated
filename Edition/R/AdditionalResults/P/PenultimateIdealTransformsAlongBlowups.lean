/- Reading edition
Derives existence of penultimate ideal transforms along marked blowup sequences from a
single-step inclusion by recursively taking quotients by exceptional ideals.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def PenultimateIdealTransformBound : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      CenterHasNormalCrossings p Z E → isBlowup π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        (penultimateIdeal k p A μ).comap π ≤
          exceptionalIdeal π Z * penultimateIdeal k (π ≫ p) A₁ μ

theorem smooth_structure_map_comp {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : MarkedBlowupSequence q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.structureMap2 i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.structureMap2 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [BlowupSequence2.stage_map_zero]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.structureMap2 (j + 1) ≫ q = u.stepMap2 j ≫ (u.structureMap2 j ≫ q) := by
      rw [BlowupSequence2.stage_map_succ, Category.assoc]
    rw [hsucc]
    exact smooth_blowup_of_normal_crossings (u.component_union_has_normal_crossings j hj) (u.step_center_spec j hj)

private theorem le_pow_one_of_le2 {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem penultimate_ideal_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    penultimateIdeal k p I m = penultimateIdeal k p' J m := by
  subst hp
  subst hI
  rfl

namespace MarkedBlowupSequence

def exceptionalQuotient {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj2 i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.obj2 (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.obj2 (i + 1)) := hN (i + 1) hi
  exceptionalPowerQuotient (u.stepMap2 i) (u.center i) b 1 (u.step_center_spec i hi)
    (le_pow_one_of_le2 hb)

theorem exceptional_mul_quotient_eq_comap {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj2 i).IdealSheafData) (hb : b ≤ u.center i) :
    exceptionalIdeal (u.stepMap2 i) (u.center i) * u.exceptionalQuotient hN i hi b hb =
      b.comap (u.stepMap2 i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj2 (i + 1)) := hN (i + 1) hi
  have h := exceptional_pow_mul_quotient (u.stepMap2 i) (u.center i) b 1
    (u.step_center_spec i hi) (le_pow_one_of_le2 hb)
  rw [pow_one] at h
  exact h

theorem exceptional_quotient_unique2 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj2 i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.obj2 (i + 1)).IdealSheafData)
    (hc : exceptionalIdeal (u.stepMap2 i) (u.center i) * c = b.comap (u.stepMap2 i)) :
    c = u.exceptionalQuotient hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj2 (i + 1)) := hN (i + 1) hi
  have h : exceptionalIdeal (u.stepMap2 i) (u.center i) ^ 1 * c = b.comap (u.stepMap2 i) := by
    rw [pow_one]; exact hc
  exact eq_exceptional_power_quotient (u.stepMap2 i) (u.center i) b 1 (u.step_center_spec i hi)
    (le_pow_one_of_le2 hb) c h

theorem quotient_le_next_penultimate_ideal {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (hIndexLe9 : PenultimateIdealTransformBound.{u})
    (u : MarkedBlowupSequence q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.structureMap2 i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structureMap2 i ≫ q)]
    [AlgebraicGeometry.Smooth (u.structureMap2 (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structureMap2 (i + 1) ≫ q)]
    (b : (u.obj2 i).IdealSheafData) (hb : b ≤ u.center i)
    (hbLe7 : b ≤ penultimateIdeal k (u.structureMap2 i ≫ q) (u.ideal i) μ) :
    u.exceptionalQuotient hN i hi b hb ≤
      penultimateIdeal k (u.structureMap2 (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj2 (i + 1)) := hN (i + 1) hi
  have hStepComp : u.stepMap2 i ≫ (u.structureMap2 i ≫ q) = u.structureMap2 (i + 1) ≫ q := by
    rw [← Category.assoc, ← BlowupSequence2.stage_map_succ]
  have : AlgebraicGeometry.Smooth (u.stepMap2 i ≫ (u.structureMap2 i ≫ q)) := by
    rw [hStepComp]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.stepMap2 i ≫ (u.structureMap2 i ≫ q)) := by
    rw [hStepComp]; infer_instance
  have hIdealLePow : u.ideal i ≤ u.center i ^ μ :=
    le_center_pow_of_order_locus (u.structureMap2 i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.component_union_has_normal_crossings i hi) μ (u.stepValid i hi)
  have hLevelStep := hIndexLe9 k (u.obj2 i) (u.obj2 (i + 1)) (u.structureMap2 i ≫ q) (u.stepMap2 i)
    (u.center i) (u.boundary i) (u.component_union_has_normal_crossings i hi) (u.step_center_spec i hi)
    (u.ideal i) μ hμ hIdealLePow (u.ideal (i + 1)) (u.idealStep i hi)
  have hM : penultimateIdeal k (u.stepMap2 i ≫ (u.structureMap2 i ≫ q)) (u.ideal (i + 1)) μ =
      penultimateIdeal k (u.structureMap2 (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    penultimate_ideal_congr _ _ hStepComp _ _ rfl μ
  rw [hM] at hLevelStep
  have h1 : exceptionalIdeal (u.stepMap2 i) (u.center i) * u.exceptionalQuotient hN i hi b hb =
      b.comap (u.stepMap2 i) := exceptional_mul_quotient_eq_comap u hN i hi b hb
  have hF : isEffectiveCartierIdeal (exceptionalIdeal (u.stepMap2 i) (u.center i)) :=
    ((smooth_effective_cartier_divisor_iff (u.stepMap2 i ≫ (u.structureMap2 i ≫ q)) _).1
      (exceptional_smooth_cartier (u.component_union_has_normal_crossings i hi) (u.step_center_spec i hi))).1
  refine hF.le_of_mul_le_mul_left4 ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.stepMap2 i) hbLe7) hLevelStep

end MarkedBlowupSequence

private def iteratedPenultimateTransform {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSequence q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 i)) :
    ∀ i : ℕ, (u.obj2 i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.obj2 j).IdealSheafData)
    ((penultimateIdeal k q A' μ).comap u.isoZero.hom)
    (fun j hjLe =>
      if h : j + 1 ≤ u.length then
        @colonIdealSheaf (u.obj2 (j + 1)) (hN (j + 1) h) (hjLe.comap (u.stepMap2 j))
          (exceptionalIdeal (u.stepMap2 j) (u.center j))
      else ⊤) i

private theorem iterated_penultimate_transform_succ {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSequence q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 i)) (i : ℕ) :
    iteratedPenultimateTransform u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @colonIdealSheaf (u.obj2 (i + 1)) (hN (i + 1) h)
          ((iteratedPenultimateTransform u hN i).comap (u.stepMap2 i))
          (exceptionalIdeal (u.stepMap2 i) (u.center i))
      else ⊤ := rfl

private def stagePenultimateIdeal {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSequence q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.obj2 i).IdealSheafData :=
  haveI := smooth_structure_map_comp u i hi
  penultimateIdeal k (u.structureMap2 i ≫ q) (u.ideal i) μ

theorem penultimate_existence_of_step_bound (h : PenultimateIdealTransformBound.{u}) :
    PenultimateIdealTransformExistence.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN hqProp
  have hSmoothAll : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.structureMap2 i ≫ q) :=
    fun i hi => smooth_structure_map_comp u i hi
  have hCenterAll : ∀ i : ℕ, i < u.length →
      isEffectiveCartierIdeal (exceptionalIdeal (u.stepMap2 i) (u.center i)) := by
    intro i hi
    have := hSmoothAll i hi.le
    exact ((smooth_effective_cartier_divisor_iff (u.stepMap2 i ≫ (u.structureMap2 i ≫ q)) _).1
      (exceptional_smooth_cartier (u.component_union_has_normal_crossings i hi) (u.step_center_spec i hi))).1
  have hLeCenter : ∀ i : ℕ, (hi : i < u.length) →
      iteratedPenultimateTransform u hN i ≤ stagePenultimateIdeal u i hi.le → iteratedPenultimateTransform u hN i ≤ u.center i := by
    intro i hi hM
    have := hSmoothAll i hi.le
    refine hqProp i hi (iteratedPenultimateTransform u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.obj2 i))) ⊆ orderLocus (u.ideal i) μ :=
      u.stepValid i hi
    have h2 : (((stagePenultimateIdeal u i hi.le).support : Set ↥(u.obj2 i))) = orderLocus (u.ideal i) μ := by
      show (((penultimateIdeal k (u.structureMap2 i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.obj2 i))) = _
      rw [penultimateIdeal_eq_iterate]
      exact support_iterated_deriv_eq_order_locus k (u.structureMap2 i ≫ q) (u.ideal i) hμ
    have h3 : (((stagePenultimateIdeal u i hi.le).support : Set ↥(u.obj2 i))) ⊆
        (((iteratedPenultimateTransform u hN i).support : Set ↥(u.obj2 i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → iteratedPenultimateTransform u hN i ≤ u.center i →
      exceptionalIdeal (u.stepMap2 i) (u.center i) * iteratedPenultimateTransform u hN (i + 1) =
        (iteratedPenultimateTransform u hN i).comap (u.stepMap2 i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.obj2 (i + 1)) := hN (i + 1) hi'
    have hI : (iteratedPenultimateTransform u hN i).comap (u.stepMap2 i) ≤
        exceptionalIdeal (u.stepMap2 i) (u.center i) ^ 1 :=
      comap_le_exceptional_pow (u.stepMap2 i) (le_pow_one_of_le2 hb)
    rw [pow_one] at hI
    have hc : iteratedPenultimateTransform u hN (i + 1) =
        @colonIdealSheaf (u.obj2 (i + 1)) (hN (i + 1) hi')
          ((iteratedPenultimateTransform u hN i).comap (u.stepMap2 i))
          (exceptionalIdeal (u.stepMap2 i) (u.center i)) := by
      rw [iterated_penultimate_transform_succ, dif_pos hi']
    rw [hc]
    exact (hCenterAll i hi).mul_colon_ideal_sheaf_of_le hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → iteratedPenultimateTransform u hN i ≤ stagePenultimateIdeal u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := hSmoothAll 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show iteratedPenultimateTransform u hN 0 ≤ penultimateIdeal k (u.structureMap2 0 ≫ q) (u.ideal 0) μ
      have e1 : penultimateIdeal k (u.structureMap2 0 ≫ q) (u.ideal 0) μ =
          penultimateIdeal k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        penultimate_ideal_congr _ _ (by rw [BlowupSequence2.stage_map_zero]) _ _ u.boundary5 μ
      have e2 : penultimateIdeal k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (penultimateIdeal k q A' μ).comap u.isoZero.hom := by
        simp only [penultimateIdeal_eq_iterate]
        exact iterated_deriv_ideal_sheaf_smooth_comap k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have hPrev := ih hj.le
      have hb := hLeCenter j hj hPrev
      have hw : iteratedPenultimateTransform u hN (j + 1) = u.exceptionalQuotient hN j hj (iteratedPenultimateTransform u hN j) hb :=
        MarkedBlowupSequence.exceptional_quotient_unique2 u hN j hj (iteratedPenultimateTransform u hN j) hb
          (iteratedPenultimateTransform u hN (j + 1)) (heq' j hj hb)
      have := hSmoothAll j hj.le
      have := hSmoothAll (j + 1) hj1
      rw [hw]
      exact MarkedBlowupSequence.quotient_le_next_penultimate_ideal h u hμ hN j hj
        (iteratedPenultimateTransform u hN j) hb hPrev
  exact ⟨iteratedPenultimateTransform u hN, rfl, fun i hi => heq' i hi (hLeCenter i hi (main i hi.le)),
    fun i hi => hLeCenter i hi (main i hi.le)⟩

end SchemeGeometry

end
