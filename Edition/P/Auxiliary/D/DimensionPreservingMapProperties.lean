/- Reading edition
Shows that dimension-preserving maps keep total mass, bottom, first moment and norm, are
one-Lipschitz on filtrations, and decomposes flag gradings and interval maps through
lattice, intersection and matrix identities.
-/

module

public import P.Auxiliary.D.DimensionTheoryConstructions
import P.Auxiliary.G.GradedLiftIntervalOrderIso
import P.Auxiliary.B.BlockAssemblyOfFiltrationIntervals
import P.Auxiliary.B.BlockSubquotientIntervalLifts
import P.Auxiliary.Q.QuotientLatticeRepresentatives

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
theorem mass2 : N.mass2 = M.mass2 := by
  rw [FiniteRankModel.mass2, FiniteRankModel.mass2, ← d.graph_subgroup_top_eq Unit, d.rank_split_eq]
theorem split_bot : d.inducedMap ι ⊥ = ⊥ := by
  by_contra hNonzero
  have hlt := dim_strictMono (bot_lt_iff_ne_bot.2 hNonzero)
  simp only [d.rank_split_eq, dim_bot, lt_self_iff_false] at hlt
theorem split_map_of_invertible [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : d.inducedMap κ (A.map t) = (d.inducedMap ι A).map t :=
  QuotientLift.split_map_of_invertible d h' A
theorem split_replicate {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.inducedMap (ι × J) (SubmoduleModel.Sub.stack A) = SubmoduleModel.Sub.stack fun j => d.inducedMap ι (A j) :=
  QuotientLift.split_replicate d A
theorem lipschitz_one_transfer : LipschitzWith 1 d.toFiltration3 :=
  Filtration2.lipschitz_map (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit)
theorem inner_add_inner_nonpos (x y : M.F) : pairing2 x y ≤ pairing2 (d.toFiltration3 x) (d.toFiltration3 y) :=
  (Filtration2.inner_le_map_and_norm_map (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x y).1
theorem normOf_transfer (x : M.F) : norm2 (d.toFiltration3 x) = norm2 x :=
  (Filtration2.inner_le_map_and_norm_map (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x x).2
theorem transfer_preserves_total (x : M.F) : (d.toFiltration3 x).extendedGroupLaw = x.extendedGroupLaw :=
  Filtration2.distribution_map (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x
theorem transfer_preserves_degree (x : M.F) : (d.toFiltration3 x).mean2 = x.mean2 :=
  Filtration2.degree_map2 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x
theorem transfer_smul (t : ℝ≥0) (x : M.F) : d.toFiltration3 (t • x) = t • d.toFiltration3 x :=
  Filtration2.map_smul2 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) t x
theorem transfer_zero : d.toFiltration3 0 = 0 :=
  Filtration2.map_zero3 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit)
theorem transfer_add_of_inner_eq {x y : M.F} (h : pairing2 (d.toFiltration3 x) (d.toFiltration3 y) = pairing2 x y) :
    d.toFiltration3 (x ⊞₂ y) = d.toFiltration3 x ⊞₂ d.toFiltration3 y :=
  Filtration2.map_box_of_inner_eq (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x y h
theorem transfer_equiv_of_dist_eq {x x' : M.F} (h : Filtration2.IsOpposite x x') (e : dist (d.toFiltration3 x) (d.toFiltration3 x') = dist x x') :
    Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x') :=
  Filtration2.IsOpposite.map2 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) h e
end DimensionPreservingMap

namespace DescendingFlag
variable (C : M.DescendingFlag)
theorem combined_span_mono (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  QuotientLift.combined_span_mono C j
theorem rank_chain_inf_eq_sum (S T : M.Sub ι) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, size2 (intervalMap (C.combined_span_mono j) ι S ⊓ intervalMap (C.combined_span_mono j) ι T) :=
  QuotientLift.rank_chain_inf_eq_sum C S T
theorem exists_chain_product_iso : ∃ φ : (FiniteRankModel.stack fun j => M.interval _ _ (C.combined_span_mono j)).toSubmoduleModel.Hom C.inducedMap.toSubmoduleModel,
    PreservesDim φ ∧ ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (SubmoduleModel.piSub fun j => intervalMap (C.combined_span_mono j) ι S) = C.gradedMap ι S :=
  QuotientLift.exists_chain_product_iso C
theorem exists_lifted_group_action {G : Type} [Group G] (a : GroupAction2 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : GroupAction2 G C.inducedMap, C.pushforward2.IsEquivariant a b ∧
      ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S) :=
  QuotientLift.exists_lifted_group_action C a h
theorem chain_transfer_equiv {n n' : M.F} (h : Filtration2.IsOpposite n n') (hc : ∀ j, Filtration2.IsCellSplit n n' (C.c j)) :
    Filtration2.IsOpposite (C.gradedFiltration n) (C.gradedFiltration n') :=
  QuotientLift.chain_transfer_equiv C h hc
end DescendingFlag

section SubInterval
variable {b a : M.Sub Unit} (h : b ≤ a)
open SubobjectBounds
@[simp] theorem quotientTransfer_step (x : M.F) (c : ℝ) : (intervalFiltration h x).step c = intervalMap h Unit (x.step c) := rfl
theorem quotient_surjective : Function.Surjective (intervalMap h ι) :=
  fun T => ⟨four_point_height_bound T, intervalMap_gradedLift T⟩
theorem quotient_le_iff {S T : M.Sub ι} :
    intervalMap h ι S ≤ intervalMap h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← graded_lift_le_iff, interval_lift_interval_map, interval_lift_interval_map]
  exact ⟨fun l => le_sup_left.trans l, fun l => sup_le l le_sup_right⟩
theorem quotient_inf_of_le {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    intervalMap h ι (S ⊓ T) = intervalMap h ι S ⊓ intervalMap h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SubmoduleModel.Sub.pow_mono h)
  apply graded_lift_injective
  rw [above_inf, interval_lift_interval_map, interval_lift_interval_map, interval_lift_interval_map, sup_eq_left.2 hb,
    inf_inf_distrib_right, sup_comm _ (b.pow ι), sup_comm _ (b.pow ι), sup_inf_assoc_of_le _ hb]
theorem quotient_sup_of_le {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    intervalMap h ι (S ⊔ T) = intervalMap h ι S ⊔ intervalMap h ι T := by
  apply graded_lift_injective
  rw [above_sup, interval_lift_interval_map, interval_lift_interval_map, interval_lift_interval_map, inf_eq_left.2 hT, sup_comm S T,
    sup_inf_assoc_of_le S hT, sup_comm T, sup_sup_distrib_right]
theorem map_quotient_le (t : Matrix κ ι R) (S : M.Sub ι) :
    (intervalMap h ι S).map t ≤ intervalMap h κ (S.map t) := by
  rw [← graded_lift_le_iff, interval_lift_map, interval_lift_interval_map, interval_lift_interval_map, SubmoduleModel.Sub.map_sup2]
  exact sup_le (sup_le (le_sup_of_le_left (le_inf (SubmoduleModel.Sub.map_mono2 t inf_le_left)
    ((SubmoduleModel.Sub.map_mono2 t inf_le_right).trans (SubmoduleModel.Sub.map_pow_le t a))))
    (le_sup_of_le_right (SubmoduleModel.Sub.map_pow_le t b))) le_sup_right
theorem quotient_map_of_le (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    intervalMap h κ (S.map t) = (intervalMap h ι S).map t := by
  refine le_antisymm ?_ (map_quotient_le h t S)
  rw [← graded_lift_le_iff, interval_lift_map, interval_lift_interval_map, interval_lift_interval_map, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (SubmoduleModel.Sub.map_mono2 t le_sup_left)) _
theorem quotient_inner_eq (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    Filtration2.jointMeasure (intervalFiltration h x) (intervalFiltration h y) = Filtration2.jointMeasure (Filtration2.upper_companion b a x) (Filtration2.upper_companion b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [intervalFiltration_eq_map, intervalFiltration_eq_map]
  exact Filtration2.joint_measure_map _ _ _ (fun c e => (intervalOrderIso h).map_inf c e) _ _
theorem lipschitz_one_quotient : LipschitzWith 1 (intervalFiltration h) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [intervalFiltration] using Filtration2.dist_map_bounded_le (intervalMap h Unit) 1 (interval_map_val_sub_le h) (interval_map_top h Unit)
      (interval_map_bot h Unit) x y
end SubInterval
end FiniteRankModel

end AuxiliaryTheory
