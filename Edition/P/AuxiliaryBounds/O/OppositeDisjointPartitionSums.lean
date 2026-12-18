/- Reading edition
Extends path scaling to zero and combines cancellation on disjoint supports to show that
reductions of weighted positive and negative partition sums are opposite.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OppositeReduction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L)

namespace DisjointPathCancellation

def scalePathOrZero (ξ : ℝ≥0) (x : PartitionPath CoordSlot) : PartitionPath CoordSlot := if ξ = 0 then PartitionPath.zeroPath else x.rescaleTime (ξ : ℝ)

variable {K : Type} [Field K] (M : EquivariantModel K)

theorem model_scale_path_or_zero (ξ : ℝ≥0) {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : M.F (scalePathOrZero ξ x) = ξ • M.F x := by
  unfold scalePathOrZero
  split_ifs with hξ
  · subst hξ
    rw [M.embed_base_eq_zero, MetricCone.zero_smul2]
  · exact M.scale ξ x hξ hx

theorem scale_path_or_zero_adapted (ξ : ℝ≥0) {x : PartitionPath CoordSlot} {J : Finset CoordSlot} (hx : x.IsFinitelyAdapted) (hIndexJ : x.AdaptedTo J) :
    (scalePathOrZero ξ x).IsFinitelyAdapted ∧ (scalePathOrZero ξ x).AdaptedTo J := by
  unfold scalePathOrZero
  split_ifs with hξ
  · exact ⟨chainClosure_reachable.zero, PartitionPath.topPath_adapted⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨chainClosure_reachable.scale hx h0, hIndexJ.rescaleTime h0⟩

theorem foldr_box_sum_smul {ι : Type} (g : finiteRenamingGroup CoordSlot) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, EquivariantModel.smul_eq_actOn, M.actOn_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [EquivariantModel.smul_eq_actOn]
    rw [M.actOn_add]

theorem adapted_list_sum_and_model_eq {ι : Type} [DecidableEq ι] (I : ι → Finset CoordSlot) (l : List ι) (x : ι → PartitionPath CoordSlot) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).IsFinitelyAdapted ∧ (x i).AdaptedTo (I i)) :
    (PartitionPath.listSum2 (l.map x)).IsFinitelyAdapted ∧ (PartitionPath.listSum2 (l.map x)).AdaptedTo (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (PartitionPath.listSum2 (l.map x)) := by
  induction l with
  | nil => exact ⟨chainClosure_reachable.zero, PartitionPath.topPath_adapted, M.embed_base_eq_zero.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : PartitionPath.listSum2 ((a :: l).map x) = (x a).add (PartitionPath.listSum2 (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨chainClosure_reachable.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem list_sums_cancel_of_disjoint {ι : Type} [DecidableEq ι] (I : ι → Finset CoordSlot) (l : List ι) (x y : ι → PartitionPath CoordSlot) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).IsFinitelyAdapted ∧ (x i).AdaptedTo (I i))
    (hy : ∀ i ∈ l, (y i).IsFinitelyAdapted ∧ (y i).AdaptedTo (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (PartitionPath.listSum2 (l.map x)) ⊞₂ M.F (PartitionPath.listSum2 (l.map y)) = 0 := by
  induction l with
  | nil => rw [show PartitionPath.listSum2 (([] : List ι).map x) = PartitionPath.zeroPath from rfl,
      show PartitionPath.listSum2 (([] : List ι).map y) = PartitionPath.zeroPath from rfl, M.embed_base_eq_zero, box_zero]
  | cons a l ih =>
    have hNodup := List.nodup_cons.mp hnd
    have hPairwiseDisjoint : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).IsFinitelyAdapted ∧ (x i).AdaptedTo (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).IsFinitelyAdapted ∧ (y i).AdaptedTo (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih hNodup.2 hPairwiseDisjoint hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have hXMem := adapted_list_sum_and_model_eq M I l x hNodup.2 hPairwiseDisjoint hx'
    have hYMem := adapted_list_sum_and_model_eq M I l y hNodup.2 hPairwiseDisjoint hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hNodup.1 (he ▸ hj'))
    rw [show PartitionPath.listSum2 ((a :: l).map x) = (x a).add (PartitionPath.listSum2 (l.map x)) from rfl,
      show PartitionPath.listSum2 ((a :: l).map y) = (y a).add (PartitionPath.listSum2 (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 hXMem.2.1 hd, M.add _ _ _ _ hya.2 hYMem.2.1 hd, box_comm (M.F (x a)), box_comm (M.F (y a))]
    have p1 : MetricCone.Orthogonal2 (M.F (x a)) (M.F (y a)) (M.F (PartitionPath.listSum2 (l.map x))) := by
      unfold MetricCone.Orthogonal2
      rw [M.inner_embed_of_disjoint hXMem.2.1 hxa.2 hd.symm, M.inner_embed_of_disjoint hXMem.2.1 hya.2 hd.symm, add_zero]
    have p2 : MetricCone.Orthogonal2 (M.F (x a)) (M.F (y a)) (M.F (PartitionPath.listSum2 (l.map y))) := by
      unfold MetricCone.Orthogonal2
      rw [M.inner_embed_of_disjoint hYMem.2.1 hxa.2 hd.symm, M.inner_embed_of_disjoint hYMem.2.1 hya.2 hd.symm, add_zero]
    exact (box_opposite_pairs_compatible (hxy a List.mem_cons_self) ih' p1 p2).1

theorem smul_top_eq_renamed_scaled_path (c : ℝ≥0) (g : RenamingGroup) (J : Finset CoordSlot) :
    c • (SignedDigitExpansion.mk g J).top M = g • M.F (scalePathOrZero c (PartitionPath.F (agreeOn J))) := by
  have hp : (PartitionPath.F (agreeOn J)).IsFinitelyAdapted := by
    have := partitionPath_isAdapted (Locality.loc_restrict J)
    rwa [ker_restrict] at this
  rw [SignedDigitExpansion.decomposition_eq, model_scale_path_or_zero M c hp]
  show c • (g • M.F (PartitionPath.F (Setoid.ker (restrictTo J)))) = _
  rw [ker_restrict]
  exact (smul_nnreal_comm M g c _).symm

theorem smul_neg_eq_renamed_scaled_path (c : ℝ≥0) (g : RenamingGroup) (J : Finset CoordSlot) :
    c • (SignedDigitExpansion.mk g J).neg2 M = g • M.F (scalePathOrZero c (PartitionPath.negStep ⊤ J)) := by
  rw [model_scale_path_or_zero M c (negStep_top_adapted J)]
  exact (smul_nnreal_comm M g c _).symm

theorem scaled_top_neg_cancel (c : ℝ≥0) (J : Finset CoordSlot) :
    M.F (scalePathOrZero c (PartitionPath.F (agreeOn J))) ⊞₂ M.F (scalePathOrZero c (PartitionPath.negStep ⊤ J)) = 0 := by
  rw [model_scale_path_or_zero M c (partitionPath_isAdapted (Locality.loc_restrict J) |> fun h => by rwa [ker_restrict] at h), model_scale_path_or_zero M c (negStep_top_adapted J)]
  exact Filtration2.IsOpposite.smul (M.embed_negPair J) c

end DisjointPathCancellation

theorem reduce_boxSum_top_neg_opposite {ι : Type} (s : Finset ι) (g : RenamingGroup) (I : ι → Finset CoordSlot)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    Filtration2.IsOpposite (h.restrictValue p (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).top h.W))
      (h.restrictValue p (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).neg2 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have hFinsetImageProperty : ∀ J : Finset CoordSlot, (PartitionPath.F (agreeOn J)).IsFinitelyAdapted := fun J => by
    have := partitionPath_isAdapted (Locality.loc_restrict J)
    rwa [ker_restrict] at this
  have hT : ∀ i ∈ s.toList, (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.F (agreeOn (I i)))).IsFinitelyAdapted ∧
      (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.F (agreeOn (I i)))).AdaptedTo (I i) := fun i _ =>
    DisjointPathCancellation.scale_path_or_zero_adapted (c i) (hFinsetImageProperty (I i)) (PartitionPath.supported_F le_rfl)
  have hN : ∀ i ∈ s.toList, (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.negStep ⊤ (I i))).IsFinitelyAdapted ∧
      (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.negStep ⊤ (I i))).AdaptedTo (I i) := fun i _ =>
    DisjointPathCancellation.scale_path_or_zero_adapted (c i) (negStep_top_adapted (I i)) (PartitionPath.supported_negative_step le_top)
  have hTopEq := DisjointPathCancellation.adapted_list_sum_and_model_eq h.W I s.toList _ hnd hdis hT
  have hNormEq := DisjointPathCancellation.adapted_list_sum_and_model_eq h.W I s.toList _ hnd hdis hN
  have eT : (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).top h.W) =
      g • h.W.F (PartitionPath.listSum2 (s.toList.map fun i => DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.F (agreeOn (I i))))) := by
    unfold coneSum
    rw [show (fun i => c i • (SignedDigitExpansion.mk g (I i)).top h.W) =
        fun i => g • h.W.F (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.F (agreeOn (I i)))) from
        funext fun i => DisjointPathCancellation.smul_top_eq_renamed_scaled_path h.W (c i) g (I i), DisjointPathCancellation.foldr_box_sum_smul, hTopEq.2.2]
  have hSumEq : (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) =
      g • h.W.F (PartitionPath.listSum2 (s.toList.map fun i => DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.negStep ⊤ (I i)))) := by
    unfold coneSum
    rw [show (fun i => c i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) =
        fun i => g • h.W.F (DisjointPathCancellation.scalePathOrZero (c i) (PartitionPath.negStep ⊤ (I i))) from
        funext fun i => DisjointPathCancellation.smul_neg_eq_renamed_scaled_path h.W (c i) g (I i), DisjointPathCancellation.foldr_box_sum_smul, hNormEq.2.2]
  rw [eT, hSumEq]
  unfold Filtration2.IsOpposite
  simp only [EquivariantModel.smul_eq_actOn]
  rw [h.reduce_action p, h.reduce_action p, h.reduce_filtration_of_adapted p _ hTopEq.1, h.reduce_filtration_of_adapted p _ hNormEq.1, ← EquivariantModel.actOn_add,
    DisjointPathCancellation.list_sums_cancel_of_disjoint (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => DisjointPathCancellation.scaled_top_neg_cancel (h.A.res p.1.P) (c i) (I i)), EquivariantModel.actOn_zero]

end ZeroEstimates.Field.Quantitative2.LowerBound.OppositeReduction
