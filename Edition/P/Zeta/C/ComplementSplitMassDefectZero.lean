/- Reading edition
Verifies vanishing first moments, joint nondegeneracy, and existence of canceling
opposites for split tower summands to prove that the section mass defect between the
complementary sum and split profile tower vanishes.
-/

module
public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.P.PlacePairingSectionDefectInequality
public import P.Zeta.C.CascadeFrameNondegeneracy
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Zeta.S.SplitFamilyFlatSubcone
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem firstMoment_finsetBoxSum_zero {E : ZeroDensityData2 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).mean2 = 0) : (coneSum s u).mean2 = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => simp [Filtration2.first_moment_eq_zero2]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Filtration2.degree_box, ih, hu, add_zero]

theorem loc_split_pair_and_H {E : ZeroDensityData2 L} (F : E.DescentStepData) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have hTupleLocal : Loc (fun ω => (F.X.baseCoord7 ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.exists_uniform_multiplier_of_lifts.1
  have key : ∀ ω ω', (F.X.baseCoord7 ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.baseCoord7 ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.baseVal3 i ω = F.X.baseVal3 i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.baseVal3 i ω = F.X.baseVal3 i ω' := fun i => by
      funext c
      simp only [Local2.ModularCascade.Construction3.baseVal3, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold Local2.ModularCascade.Construction3.T; rw [h1]
    | succ i ih =>
      funext c
      unfold Local2.ModularCascade.Construction3.T
      rw [ih, ha]
  refine ⟨hTupleLocal.of_determined fun ω ω' h => ?_, hTupleLocal.of_determined fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold Local2.ModularCascade.Construction3.δ Local2.ModularCascade.Construction3.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold Local2.ModularCascade.Construction3.H
    simp only [ha]

theorem firstMoment_splitProfileTower {E : ZeroDensityData2 L} (F : E.DescentStepData) : (splitProfileTower F).mean2 = 0 := by
  refine firstMoment_finsetBoxSum_zero _ _ fun j => ?_
  have hm : (partitionValue E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted (loc_split_pair_and_H F j).1)).1
  rw [Filtration2.degree_smul, hm, mul_zero]

theorem firstMoment_complementTowerSum {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) (hC : Loc C) :
    (complementTowerSum F C).mean2 = 0 := by
  unfold complementTowerSum
  have hm : (partitionValue E.w.W C).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted hC)).1
  rw [Filtration2.degree_box, firstMoment_finsetBoxSum_zero _ _ fun j => ?_, Filtration2.degree_smul, hm, mul_zero, add_zero]
  have hj : (partitionValue E.w.W (F.X.H j)).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted (loc_split_pair_and_H F j).2)).1
  rw [Filtration2.degree_smul, hj, mul_zero]

theorem firstMoment_B {E : ZeroDensityData2 L} (F : E.DescentStepData) : F.B.mean2 = 0 := by
  have hXZeroNondeg : Uniform2 (F.X.X 0) := by
    have h0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    have h1 := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 h0).2.1).1
    exact (nondegenerate_family_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  exact (E.ℛ.outputNode (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg).mean2

theorem nondegenerate_delta_H_C {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hU : Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {depth8 : ℕ} (hr : F.S.r = depth8 + 1) :
    Uniform2 (fun ω => ((fun i : Fin (depth8 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : depth8 < F.S.r := by omega
  have u1 : Uniform2 (fun ω => (F.X.upper_companion (depth8 + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine SplitFamilyFlatCone.nondegenerate_of_fiber_eq_card_eq (Local2.ModularCascade.ControlData.nondegenerate_prefixMod_V_A F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [BaseDigitsFlatCone.reduction_eq_iff_congruent, BaseDigitsFlatCone.reduction_eq_iff_congruent]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have hDeltaVANondeg : Uniform2 (fun ω => ((fun i : Fin (depth8 + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine SplitFamilyFlatCone.nondegenerate_of_fiber_eq_card_eq u1 (fun ω ω' => ⟨fun e => Local2.ModularCascade.WeightedSupportSystem.delta_determinedBy_prefixMod F.X depth8 hj0 ω ω' e,
      fun e => Local2.ModularCascade.WeightedSupportSystem.prefixMod_determinedBy_delta F.X depth8 hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hVANondeg : Uniform2 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((nondegenerate_pair_iff (E := F.X.upper_companion (depth8 + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have hVAEqIff : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local2.ModularCascade.Construction3.H_determinedBy_V_A F.X ω ω' e) (hC ω ω' e),
      fun e => hVADeterminedByHC ω ω' e⟩
  have hcard := SplitFamilyFlatCone.card_eq_of_nondegenerate_fiber_eq hVANondeg hU hVAEqIff
  refine SplitFamilyFlatCone.nondegenerate_of_fiber_eq_card_eq hDeltaVANondeg (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((hVAEqIff ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((hVAEqIff ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def otherSplitPairsWithC {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) (j : Fin F.S.r) :=
  pair2 (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem nondegenerate_split_pair_with_others {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) {depth8 : ℕ}
    (hr : F.S.r = depth8 + 1)
    (hu3 : Uniform2 (fun ω => ((fun i : Fin (depth8 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : Uniform2 (pair2 (fun ω => (F.X.δ j ω, F.X.H j ω)) (otherSplitPairsWithC F C j)) := by
  let e0 : ((Fin (depth8 + 1) → ResidueVector E.w.D F.S.P) × ((k : Fin F.S.r) → ResidueVector E.w.D (F.S.carryModulus k))) ≃
      ((k : Fin F.S.r) → ResidueVector E.w.D F.S.P × ResidueVector E.w.D (F.S.carryModulus k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => ResidueVector E.w.D F.S.P × ResidueVector E.w.D (F.S.carryModulus k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact Locality.nondegenerate_comp_equiv hu3 e

abbrev splitTowerTerm {E : ZeroDensityData2 L} (F : E.DescentStepData) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • partitionValue E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem splitTowerTerm_has_canceling_opposite {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) {depth8 : ℕ}
    (hr : F.S.r = depth8 + 1)
    (hu3 : Uniform2 (fun ω => ((fun i : Fin (depth8 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (hLocC3 : Loc C) (j : Fin F.S.r) :
    Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (splitTowerTerm F j) ∧ (splitTowerTerm F j).mean2 = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u' ∧
      Filtration2.IsOpposite (splitTowerTerm F j) u' ∧ Filtration2.CancelsOnSteps (splitTowerTerm F j) u' (complementTowerSum F C) ∧
        ∀ i, Filtration2.CancelsOnSteps (splitTowerTerm F j) u' (splitTowerTerm F i) := by
  have hL := loc_split_pair_and_H F (j : ℕ)
  refine ⟨Quantitative2.InAdaptedPathRange.smul (Quantitative2.partition_element_output hL.1) _, ?_, ?_⟩
  · have hm : (partitionValue E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted hL.1)).1
    rw [Filtration2.degree_smul, hm, mul_zero]
  obtain ⟨u', hu', hTopNegCompatible, hGradingAux2, hUpperTails2⟩ :=
    ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) (nondegenerate_split_pair_with_others F C hr hu3 j) (F.σ j).toNNReal
  have hExtSpec := Ext.polar_weighted_box E.w.toExt
  have hFixedPolarTangent : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} := ⟨by
      have h0 := polar_partitionElement (W := E.w.W) (Loc.of_determined hLocC3 (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
      rwa [partitionElement_const] at h0, fun c x hx => hExtSpec.2.2 c x hx, fun x hx y hy => hExtSpec.2.1 x y hx hy⟩
  have hLocalDataAux := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) (otherSplitPairsWithC F C j)).1
  have hK : IsBoxCone {y : E.w.W.M.F | Filtration2.CancelsOnSteps (splitTowerTerm F j) u' y} :=
    ⟨hUpperTails2 0 hFixedPolarTangent.zero hLocalDataAux.zero, fun c x hx => hTopNegCompatible.compatible_smul hx c,
      fun x hx y hy => hTopNegCompatible.compatible_box hx hy⟩
  have hDeltaHDetermined : ∀ i : Fin F.S.r, i ≠ j → determinedBy (fun ω => (F.X.δ i ω, F.X.H i ω)) (otherSplitPairsWithC F C j) := by
    intro i hij ω ω' h
    simp only [otherSplitPairsWithC, pair2, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have hHDetermined : ∀ i : Fin F.S.r, i ≠ j → determinedBy (F.X.H i) (otherSplitPairsWithC F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (hDeltaHDetermined i hij ω ω' h)
  have hCDetermined : determinedBy C (otherSplitPairsWithC F C j) := by
    intro ω ω' h
    simp only [otherSplitPairsWithC, pair2, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', hTopNegCompatible, ?_, fun i => ?_⟩
  · unfold complementTowerSum
    refine hK.box _ (hK.coneSum fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have hPartLoc := (loc_split_pair_and_H F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact hGradingAux2 _ (Invariant2.mono (partitionElement_fixedByStabilizer hPartLoc) fun ω ω' h => congrArg Prod.snd h)
      · exact hUpperTails2 _ (polar_partitionElement hPartLoc) (Invariant2.mono (partitionElement_fixedByStabilizer hPartLoc) (hHDetermined i hij))
    · exact hUpperTails2 _ (polar_partitionElement hLocC3) (Invariant2.mono (partitionElement_fixedByStabilizer hLocC3) hCDetermined)
  · by_cases hij : i = j
    · subst hij
      exact hTopNegCompatible.compatible_left
    · have hPartLoc := (loc_split_pair_and_H F (i : ℕ)).1
      exact hK.smul _ _ (hUpperTails2 _ (polar_partitionElement hPartLoc) (Invariant2.mono (partitionElement_fixedByStabilizer hPartLoc) (hDeltaHDetermined i hij)))

theorem busemann_nu_foldr_eq_gram {E : ZeroDensityData2 L} (y : E.w.W.M.F) (hy : y.mean2 = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (u i) ∧ (u i).mean2 = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u' ∧
      Filtration2.IsOpposite (u i) u' ∧ Filtration2.CancelsOnSteps (u i) u' y ∧ ∀ j, Filtration2.CancelsOnSteps (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.nu2 ((l.map u).foldr (· ⊞₂ ·) 0)) = pairing2 y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.stageFactor.b y (E.S.stageFactor.nu2 0) = pairing2 y 0
      rw [E.S.stageFactor.center_zero, E.S.stageFactor.busemann_origin, inner_zero_right2]
  | a :: l => by
      obtain ⟨hu, -, u', hu', hTopNegCompatible, hGradingAux, hUpperTails⟩ := hg a
      have ht : Filtration2.CancelsOnSteps (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact hTopNegCompatible.compatible_const 0
        | cons b l ih => exact hTopNegCompatible.compatible_box (hUpperTails b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
        clear ht
        induction l with
        | nil => exact Filtration2.first_moment_eq_zero2
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, Filtration2.degree_box, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [box_comm, ZetaTheory.ImportedHeightTransferSite.b_box_add_gram_of_opposite E.S hu hu' hTopNegCompatible ht hGradingAux htm hy, hTopNegCompatible.inner_box_left_of_compatible ht hGradingAux, busemann_nu_foldr_eq_gram y hy u hg l]

theorem sectionMassDefect_complement_split {E : ZeroDensityData2 L} (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hU : Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ZeroEstimates.sectionMassDefect E.S.stageFactor (complementTowerSum F C) (splitProfileTower F) = 0 := by
  classical
  obtain ⟨depth8, hr⟩ : ∃ depth8, F.S.r = depth8 + 1 := ⟨F.S.r - 1, by have := F.S.hOneLeR4; omega⟩
  have hu3 := nondegenerate_delta_H_C F C hU hC hVADeterminedByHC hr
  have hLocC3 : Loc C := hU.1.of_determined fun ω ω' e => congrArg Prod.snd e
  have hFamilyLocalAux := firstMoment_complementTowerSum F C hLocC3
  have key := busemann_nu_foldr_eq_gram (complementTowerSum F C) hFamilyLocalAux (splitTowerTerm F) (splitTowerTerm_has_canceling_opposite F C hr hu3 hLocC3) Finset.univ.toList
  unfold ZeroEstimates.sectionMassDefect
  rw [sub_eq_zero]
  exact key

end ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds

end
