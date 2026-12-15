/- Reading edition
Proves that suitable power inequalities persist under controlled transforms, derives order
locus inclusions, and identifies the projection maps of lifted boundary resolutions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem iSup_le_zero_eq {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace BlowupSequenceData

theorem controlled_ideal_eq_of_comap_zero_eq {X : Scheme.{u}} (d : BlowupSequenceData X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.controlledIdeal I m t = d.controlledIdeal I' m t := by
  induction t with
  | zero =>
    rw [controlledIdeal_zero, controlledIdeal_zero, ← d.proj_zero3]
    exact h
  | succ t ih =>
    rw [controlledIdeal_succ, controlledIdeal_succ, ih]

theorem boundary_list_eq_of_comap_zero_eq {X : Scheme.{u}} (d : BlowupSequenceData X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.boundaryList2 E t = d.boundaryList2 E' t := by
  induction t with
  | zero =>
    rw [boundaryList_zero, boundaryList_zero, ← d.proj_zero3]
    exact h
  | succ t ih =>
    rw [boundaryList_succ, boundaryList_succ, ih]

theorem controlled_ideal_pow_le_succ {X : Scheme.{u}} (d : BlowupSequenceData X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (hCartier2 : isEffectiveCartierIdeal (exceptionalIdeal (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ (m - l) * B =
        (d.controlledIdeal K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ m * B = (d.controlledIdeal A m t).comap (d.map t))
    (hle : d.controlledIdeal K (m - l) t ^ m ≤ d.controlledIdeal A m t ^ (m - l)) :
    d.controlledIdeal K (m - l) (t + 1) ^ m ≤ d.controlledIdeal A m (t + 1) ^ (m - l) := by
  have hKs := d.exceptional_pow_mul_controlledIdeal_succ K (m - l) t hK
  have hAs := d.exceptional_pow_mul_controlledIdeal_succ A m t hA
  have hcomap : (d.controlledIdeal K (m - l) t ^ m).comap (d.map t) ≤
      (d.controlledIdeal A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (hCartier2.pow (m * (m - l))).le_of_mul_le_mul_left4 hcomap

end BlowupSequenceData

theorem order_locus_subset_of_pow_le (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    orderLocus A m ⊆ orderLocus K (m - l) := by
  intro x hx
  rw [mem_order_locus_iff] at hx
  rw [mem_order_locus_iff]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : orderAt (A ^ (m - l)) x ≤ orderAt (K ^ m) x := order_at_antitone h x
  rw [order_at_pow k p A (m - l) x, order_at_pow k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * orderAt A x :=
    (enat_nat_mul_le_mul_iff hml m (orderAt A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * orderAt K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * orderAt A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * orderAt K x := h1
  exact (enat_nat_mul_le_mul_iff hm (m - l) (orderAt K x)).mp h3

theorem comap_bounded_iSup {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [iSup_le_zero_eq, iSup_le_zero_eq]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem mem_support_bounded_iSup {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [iSup_le_zero_eq]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, mem_support_iff_stalk_le_maximal, stalk_ideal_sup]
    refine sup_le ?_ ?_
    · exact (mem_support_iff_stalk_le_maximal _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (mem_support_iff_stalk_le_maximal _ _).mp (h (n + 1) le_rfl)

namespace BoundaryStepCompatibility

variable (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)

noncomputable abbrev boundarySubschemeInclusion : (restrictedBoundaryProblem T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev liftedStageStructureMap (t : ℕ) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2

noncomputable abbrev controlledIteratedDerivIdeal [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (l t : ℕ) : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal
    (iteratedDerivIdealSheaf T.base T.structureMap2 l I₀) (T.mult - l) t

theorem boundary_stage_map_comp_proj (t : ℕ) :
    boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t =
      s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      pushforward_blowup_sequence_iso_zero (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr
    rw [BlowupSequenceData.proj_zero3, h0, boundaryStageMap_zero, MarkedBlowupSequence.stage_map_zero, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have hBoundary := boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t
    have hStepComp : s.stepMap2 t ≫ s.structureMap2 t = s.structureMap2 (t + 1) := by
      rw [BlowupSequence2.step_eq_transition]
      exact BlowupSequence2.transition_comp_structure_map s.toBlowupSequence2 (Nat.le_succ t)
    have e1 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (BlowupSequenceData.proj_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) =
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have hCompStep : (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.stepMap2 t ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) hBoundary
    have hAssocL : (s.stepMap2 t ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t =
        s.stepMap2 t ≫ (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have hAssocR : s.stepMap2 t ≫ (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.stepMap2 t ≫ (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) :=
      congrArg (fun f => s.stepMap2 t ≫ f) ih
    have hStepCompR : s.stepMap2 t ≫ (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) =
        (s.stepMap2 t ≫ s.structureMap2 t) ≫ boundarySubschemeInclusion T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have hCompAssoc : (s.stepMap2 t ≫ s.structureMap2 t) ≫ boundarySubschemeInclusion T j hj I₀ E₀ =
        s.structureMap2 (t + 1) ≫ boundarySubschemeInclusion T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ boundarySubschemeInclusion T j hj I₀ E₀) hStepComp
    exact e1.trans (e2.trans (hCompStep.trans (hAssocL.trans (hAssocR.trans (hStepCompR.trans hCompAssoc)))))

end BoundaryStepCompatibility

end SchemeGeometry

end
