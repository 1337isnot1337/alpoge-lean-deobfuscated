/- Reading edition
Proves that fiberwise functions of mutually independent variables remain mutually
independent and decomposes the Gram pairing of a paired graded family into sums over pairs
and remaining coordinates.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.B.BalancedPairProjection
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PairedFamilyGramDecomp

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta AuxiliaryTheory.PrimeCoordinates.Locality

private theorem mutuallyIndep_of_fiber_factors {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, SampleDomain → Γ α}
    (hY : mutuallyIndep Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, SampleDomain → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : mutuallyIndep X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.exists_injective_variable_code
  let I' : κ → Finset CoordSlot := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : mutuallyIndep fun k => rename2 g (X k) := by
    refine joint_indep_of_disjoint_supports (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have hAllCoordsEqLoc : Loc fun ω => ∀ k, X k ω = c k := (Loc.stack hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, rename2 g (X k) ω = c k) = rename2 g (fun ω => ∀ k, X k ω = c k) from rfl,
    prob_rename g hAllCoordsEqLoc] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => rename2 g (X k) ω = c k) = rename2 g (fun ω => X k ω = c k) from rfl]
  exact prob_rename g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem gram_decomp_pairs_and_rest {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (hNondegPair11 : Uniform2 (pair2 B' Z)) :
    pairing2 ((shearedFamily e J u).Y (fun o => liftAdd (B' o) (Z o))) (partitionValue w.A.toEquivariantModel B') =
      ∑ π, pairing2 ((shearedFamily TransferPartitionGramBound.singlePairEquiv (fun i => J (TransferPartitionGramBound.pairCoord3 e π i)) u).Y
          (fun o => liftAdd (fun i => B' o (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => Z o (TransferPartitionGramBound.pairCoord3 e π i))))
          (partitionValue w.A.toEquivariantModel fun o i => B' o (TransferPartitionGramBound.pairCoord3 e π i)) +
        ∑ i : Rest, pairing2 ((J (e (Sum.inr i))).Y (fun o => liftAdd (B' o) (Z o) (e (Sum.inr i))))
          (partitionValue w.A.toEquivariantModel fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : SampleDomain → Box Q := fun o => liftAdd (B' o) (Z o) with hVDef
  have hV : Uniform2 V := TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hNondegPair11
  have hS : Uniform2 fun o => e.shearMatrix u (V o) := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) _ hV
  set shearedCoords : ∀ α, SampleDomain → ZMod (Q α) := fun α o => e.shearMatrix u (V o) α with hXs
  have hShearedFamily := nondegenerate_family_iff.1 (show Uniform2 fun ω α => shearedCoords α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (shearedCoords α) with hxDef
  have hXPolarAndFixed : ∀ α, InFixedPolar (x α) ∧ Invariant2 (shearedCoords α) (x α) := fun α =>
    ⟨polar_of_firstMoment_eq_zero ((J α).mean _ (hShearedFamily.1 α)), (J α).fix _ (hShearedFamily.1 α)⟩
  obtain ⟨𝒦, hKProperty, hSubcone, -⟩ := exists_flatSubcone_of_indep hShearedFamily.2 hXPolarAndFixed
  have hYEqBoxSum : (shearedFamily e J u).Y V = coneSum Finset.univ x := rfl
  let blockBoxSum : Pl ⊕ Rest → w.A.M.F := fun k =>
    Sum.elim (fun π => coneSum Finset.univ fun i : Fin 2 => x (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => x (e (Sum.inr i))) k
  have hMatrixBlockMem : ∀ k, blockBoxSum k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact hKProperty.finsetBoxSum_mem fun i _ => hSubcone _
    | inr i => exact hSubcone _
  have hreg : coneSum Finset.univ x = coneSum Finset.univ blockBoxSum := by
    refine hKProperty.cone_sum_eq_of_inner_sum_eq (fun α _ => hSubcone α) (fun k _ => hMatrixBlockMem k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [blockBoxSum, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hKProperty.sum_inner_le_inner_finset_box_sum hz fun i _ => hSubcone _]
    rfl
  let BlockData2 : Pl ⊕ Rest → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (TransferPartitionGramBound.pairCoord3 e π i))) ×
      (∀ i : Fin 2, ZMod (N (TransferPartitionGramBound.pairCoord3 e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let blockMap : ∀ k, SampleDomain → BlockData2 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z o (TransferPartitionGramBound.pairCoord3 e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let blockType : Pl ⊕ Rest → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (TransferPartitionGramBound.pairCoord3 e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let pairMap : ∀ k, SampleDomain → blockType k := fun k => match k with
    | .inl π => fun o i => B' o (TransferPartitionGramBound.pairCoord3 e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have hPairBZNondegenerate : Uniform2 fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact nondegenerate_comp_equiv hNondegPair11 f
  have hY := (nondegenerate_family_iff.1 hPairBZNondegenerate).2
  have hPairBZLoc : Loc (pair2 B' Z) := hNondegPair11.1
  have hPairMapDetermined : ∀ k, determinedBy (blockMap k) (pair2 B' Z) := by
    intro k ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω (TransferPartitionGramBound.pairCoord3 e π i))) =
        ((fun i => B' ω' (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω' (TransferPartitionGramBound.pairCoord3 e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have hPairMapLoc : ∀ k, Loc (blockMap k) := fun k => hPairBZLoc.of_determined (hPairMapDetermined k)
  have hPairMapMutuallyIndep : mutuallyIndep blockMap := by
    refine mutuallyIndep_of_fiber_factors hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) blockMap hPairMapLoc ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (TransferPartitionGramBound.pairCoord3 e π i) = B' ω' (TransferPartitionGramBound.pairCoord3 e π i) ∧
          Z ω (TransferPartitionGramBound.pairCoord3 e π i) = Z ω' (TransferPartitionGramBound.pairCoord3 e π i) := fun i => by
        have := h (TransferPartitionGramBound.pairCoord3 e π i) (by simp [TransferPartitionGramBound.pairCoord3])
        simpa using this
      show ((fun i => B' ω (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω (TransferPartitionGramBound.pairCoord3 e π i))) =
        ((fun i => B' ω' (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω' (TransferPartitionGramBound.pairCoord3 e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have hComponentDetermined : ∀ k, determinedBy (pairMap k) (blockMap k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω (TransferPartitionGramBound.pairCoord3 e π i))) =
        ((fun i => B' ω' (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω' (TransferPartitionGramBound.pairCoord3 e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have hBlocksMutuallyIndep : mutuallyIndep pairMap := mutuallyIndep.of_determinedBy hPairMapMutuallyIndep hComponentDetermined
  have hComponentLoc : ∀ k, Loc (pairMap k) := fun k => (hPairMapLoc k).of_determined (hComponentDetermined k)
  have hPartitionBEqBoxSum : partitionValue w.A.toEquivariantModel B' = coneSum Finset.univ fun k => partitionValue w.A.toEquivariantModel (pairMap k) := by
    rw [ZeroEstimates.finset_box_sum_partition_eq_joint w.A hBlocksMutuallyIndep hComponentLoc]
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have hLoNotHi : ∀ π, ¬ e.IsUpperIndex (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have hRestNotHi : ∀ i, ¬ e.IsUpperIndex (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have hOneNotHi : ¬ TransferPartitionGramBound.singlePairEquiv.IsUpperIndex (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have hPairYEq : ∀ π, (shearedFamily TransferPartitionGramBound.singlePairEquiv (fun i => J (TransferPartitionGramBound.pairCoord3 e π i)) u).Y
      (fun o => liftAdd (fun i => B' o (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => Z o (TransferPartitionGramBound.pairCoord3 e π i))) =
      blockBoxSum (Sum.inl π) := by
    intro π
    refine finsetBoxSum_congr fun i _ => ?_
    show (J (TransferPartitionGramBound.pairCoord3 e π i)).Y _ = (J (TransferPartitionGramBound.pairCoord3 e π i)).Y (shearedCoords (TransferPartitionGramBound.pairCoord3 e π i))
    congr 1
    funext o
    fin_cases i
    · exact (PairDecomposition.shear_matrix_up TransferPartitionGramBound.singlePairEquiv u _ ()).trans (PairDecomposition.shear_matrix_up e u (V o) π).symm
    · exact (PairDecomposition.shear_matrix_of_not_upper TransferPartitionGramBound.singlePairEquiv u _ 1 hOneNotHi).trans
        (PairDecomposition.shear_matrix_of_not_upper e u (V o) (e.lo π) (hLoNotHi π)).symm
  have hRestYEq : ∀ i, (J (e (Sum.inr i))).Y (fun o => liftAdd (B' o) (Z o) (e (Sum.inr i))) = blockBoxSum (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (shearedCoords (e (Sum.inr i)))
    congr 1
    funext o
    exact (PairDecomposition.shear_matrix_of_not_upper e u (V o) (e (Sum.inr i)) (hRestNotHi i)).symm
  have hPairNondegenerate : ∀ π, Uniform2 fun o => liftAdd (fun i => B' o (TransferPartitionGramBound.pairCoord3 e π i))
      (fun i => Z o (TransferPartitionGramBound.pairCoord3 e π i)) := fun π =>
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := fun i => Q (TransferPartitionGramBound.pairCoord3 e π i))
      (N := fun i => N (TransferPartitionGramBound.pairCoord3 e π i))) _ (TransferPartitionGramBound.nondegenerate_basis_pair e hNondegPair11 π)
  have hVCoordNondegenerate := (nondegenerate_family_iff.1 (show Uniform2 fun ω α => V ω α from hV)).1
  have hx : ∀ k, (blockBoxSum k).mean2 = 0 ∧ PrimeCoordinates.Invariant2 (blockMap k) (blockBoxSum k) := by
    intro k
    cases k with
    | inl π =>
      rw [← hPairYEq π]
      refine ⟨StructuralData.mean _ _ (hPairNondegenerate π), (StructuralData.fix _ _ (hPairNondegenerate π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω (TransferPartitionGramBound.pairCoord3 e π i))) =
        ((fun i => B' ω' (TransferPartitionGramBound.pairCoord3 e π i)), (fun i => Z ω' (TransferPartitionGramBound.pairCoord3 e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show liftAdd _ _ = liftAdd _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← hRestYEq i]
      refine ⟨StructuralData.mean _ _ (hVCoordNondegenerate _), (StructuralData.fix _ _ (hVCoordNondegenerate _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show liftAdd (B' ω) (Z ω) (e (Sum.inr i)) = liftAdd (B' ω') (Z ω') (e (Sum.inr i))
      simp only [liftAdd, h'.1, h'.2]
  have hy : ∀ k, (partitionValue w.A.toEquivariantModel (pairMap k)).mean2 = 0 ∧ PrimeCoordinates.Invariant2 (blockMap k) (partitionValue w.A.toEquivariantModel (pairMap k)) :=
    fun k => ⟨(w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hComponentLoc k))).1, (partitionElement_fixedByStabilizer (hComponentLoc k)).mono (hComponentDetermined k)⟩
  obtain ⟨-, -, hip⟩ := ZeroEstimates.splitPowerCoordinates hPairMapMutuallyIndep hx hy
  rw [hYEqBoxSum, hreg, hPartitionBEqBoxSum, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [hPairYEq π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [hRestYEq i]; rfl

end ZetaTheory.PairedFamilyGramDecomp
