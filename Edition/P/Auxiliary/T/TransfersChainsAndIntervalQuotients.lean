/- Reading edition
Shows rank-preserving transfers act as one-Lipschitz norm-preserving maps on filtrations,
decomposes chains into interval pieces, and proves lattice and distance properties of
interval quotient maps.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
import P.Auxiliary.I.IntervalSubmodulesAndFiltrations
import P.Auxiliary.S.StackedIntervalsToBlockSubquotients
import P.Auxiliary.I.IntervalLiftsAndGradedIntersections
import P.Auxiliary.B.BlockSubquotientRepresentatives

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open MetricCone
namespace DimensionPreservingMap
variable (d : DimensionPreservingMap M N)
@[simp] theorem toFiltration_step (x : M.F) (a : ℝ) : (d.toFiltration3 x).step a = d.inducedMap Unit (x.step a) := rfl
include d in
theorem mass2 : N.mass2 = M.mass2 := by rw [FiniteRankModel.mass2, ← d.split_top, d.rank_split_eq, FiniteRankModel.mass2]
theorem split_bot : d.inducedMap ι ⊥ = ⊥ := Filtration2.map_bot_of_val_eq _ (d.rank_split_eq ι)
theorem split_map_of_invertible [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.inducedMap κ (A.map t) = (d.inducedMap ι A).map t := BlockSubquotient.inducedMap_map_of_leftInverse d h' A
theorem split_replicate {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.inducedMap (ι × J) (SubmoduleModel.Sub.stack A) = SubmoduleModel.Sub.stack fun j => d.inducedMap ι (A j) := BlockSubquotient.inducedMap_stack d A
theorem lipschitz_one_transfer : LipschitzWith 1 d.toFiltration3 := Filtration2.lipschitz_map _ (d.rank_split_eq Unit) (d.split_top Unit)
theorem pairing_le_transfer (x y : M.F) : pairing2 x y ≤ pairing2 (d.toFiltration3 x) (d.toFiltration3 y) := (Filtration2.inner_le_map_and_norm_map _ _ _ x y).1
theorem normOf_transfer (x : M.F) : norm2 (d.toFiltration3 x) = norm2 x := (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2
theorem transfer_preserves_distribution (x : M.F) : (d.toFiltration3 x).marginalMeasure = x.marginalMeasure := Filtration2.distribution_map _ _ _ x
theorem transfer_preserves_degree (x : M.F) : (d.toFiltration3 x).firstMoment = x.firstMoment := Filtration2.firstMoment_map2 _ _ _ x
theorem transfer_smul (t : ℝ≥0) (x : M.F) : d.toFiltration3 (t • x) = t • d.toFiltration3 x := Filtration2.map_smul2 _ _ _ t x
theorem transfer_zero : d.toFiltration3 0 = 0 := Filtration2.map_zero3 _ _ _
theorem transfer_add_of_inner_eq {x y : M.F} (h : pairing2 (d.toFiltration3 x) (d.toFiltration3 y) = pairing2 x y) : d.toFiltration3 (x ⊞₂ y) = d.toFiltration3 x ⊞₂ d.toFiltration3 y :=
  Filtration2.map_box_of_inner_eq _ _ _ x y h
theorem transfer_isOpposite_of_dist_eq {x x' : M.F} (h : Filtration2.IsOpposite x x') (e : dist (d.toFiltration3 x) (d.toFiltration3 x') = dist x x') :
    Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x') := h.map2 _ _ _ e
end DimensionPreservingMap

namespace DescendingFlag
variable (C : M.DescendingFlag)
theorem succ_le_castSucc (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem rank_chain_inf_eq_sum (S T : M.Sub ι) : relativeDimension (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, relativeDimension (intervalMap (C.succ_le_castSucc j) ι S ⊓ intervalMap (C.succ_le_castSucc j) ι T) := BlockSubquotient.rank_chain_inf_eq_sum C S T
theorem exists_chain_product_hom : ∃ φ : (FiniteRankModel.stack fun j => M.interval _ _ (C.succ_le_castSucc j)).toSubmoduleModel.Hom C.gradedModel.toSubmoduleModel, PreservesDim φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (SubmoduleModel.piSub fun j => intervalMap (C.succ_le_castSucc j) ι S) = C.gradedMap ι S :=
  BlockSubquotient.exists_chain_product_hom C
theorem exists_lifted_group_action {G : Type} [Group G] (a : GroupAction2 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : GroupAction2 G C.gradedModel, C.pushforward2.IsEquivariant a b ∧
      ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S) :=
  BlockSubquotient.exists_lifted_group_action C a h
theorem isOpposite_gradedFiltration {n n' : M.F} (h : Filtration2.IsOpposite n n') (hc : ∀ j, Filtration2.IsCellSplit n n' (C.c j)) :
    Filtration2.IsOpposite (C.gradedFiltration n) (C.gradedFiltration n') := BlockSubquotient.isOpposite_gradedFiltration C h hc
end DescendingFlag

section SubInterval
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem quotientTransfer_step (x : M.F) (c : ℝ) : (intervalFiltration h x).step c = intervalMap h Unit (x.step c) := rfl
theorem quotient_surjective : Function.Surjective (intervalMap h ι) := fun T => ⟨_, DimensionConstructions.intervalMap_gradedLift T⟩
theorem quotient_le_iff {S T : M.Sub ι} :
    intervalMap h ι S ≤ intervalMap h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← DimensionConstructions.graded_lift_le_iff, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, sup_le_iff, and_iff_left le_sup_right]
theorem quotient_inf_of_le {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    intervalMap h ι (S ⊓ T) = intervalMap h ι S ⊓ intervalMap h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SubmoduleModel.Sub.pow_mono h)
  refine DimensionConstructions.graded_lift_injective ?_
  rw [DimensionConstructions.gradedLift_inf, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem quotient_sup_of_le {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    intervalMap h ι (S ⊔ T) = intervalMap h ι S ⊔ intervalMap h ι T := by
  refine DimensionConstructions.graded_lift_injective ?_
  rw [DimensionConstructions.gradedLift_sup, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem map_quotient_le (t : Matrix κ ι R) (S : M.Sub ι) : (intervalMap h ι S).map t ≤ intervalMap h κ (S.map t) := by
  rw [← DimensionConstructions.graded_lift_le_iff, DimensionConstructions.interval_lift_map, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map]
  exact sup_le (DimensionConstructions.map_gradedPiece_le t S a b) le_sup_right
theorem quotient_map_of_le (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    intervalMap h κ (S.map t) = (intervalMap h ι S).map t := by
  refine le_antisymm ?_ (map_quotient_le h t S)
  rw [← DimensionConstructions.graded_lift_le_iff, DimensionConstructions.interval_lift_map, DimensionConstructions.interval_lift_interval_map, DimensionConstructions.interval_lift_interval_map, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (SubmoduleModel.Sub.map_mono2 t le_sup_left)) _
theorem quotient_jointMeasure_eq (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    Filtration2.jointMeasure (intervalFiltration h x) (intervalFiltration h y) = Filtration2.jointMeasure (Filtration2.restrictInterval b a x) (Filtration2.restrictInterval b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [DimensionConstructions.intervalFiltration_eq_map, DimensionConstructions.intervalFiltration_eq_map]
  exact Filtration2.joint_measure_map _ _ _ (DimensionConstructions.intervalOrderIso h).map_inf _ _
theorem lipschitz_one_quotient : LipschitzWith 1 (intervalFiltration h) :=
  .mk_one fun x y => (Filtration2.dist_map_bounded_le (intervalMap h Unit) 1 _ _ _ x y).trans_eq (by simp)
end SubInterval
end FiniteRankModel

end AuxiliaryTheory
