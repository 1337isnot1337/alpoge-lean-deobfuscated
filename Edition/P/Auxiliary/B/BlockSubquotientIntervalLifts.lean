/- Reading edition
Lifts submodules of interval and block subquotient theories into the ambient system,
proving lattice compatibility, dimension formulas as sums over blocks, and transfer of
group actions and complements.
-/

module

public import P.Auxiliary.B.BlockAndUnitDropSubspaces

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace QuotientLift
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem comap_eq_of_left_inverse {P : FiniteRankModel.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : SubmoduleModel.Sub.comap2 (M := P.toSubmoduleModel) t ⊥ = ⊥ := by
  ext x
  rw [SubmoduleModel.Sub.mem_comap2, val_bot2, val_bot2, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← arithmeticAction_one_apply (R := R) x, ← h, arithmeticAction_mul_apply, hx, map_zero], (· ▸ map_zero _)⟩

section DimensionPreservingMap
variable (d : DimensionPreservingMap M N)

theorem split_map_of_invertible [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.inducedMap κ (A.map t) = (d.inducedMap ι A).map t := by
  refine (eq_of_le_of_dim_le (d.map_le t A) ?_).symm
  rw [d.rank_split_eq, dim_map_of_comap_bot (comap_eq_of_left_inverse (P := M) h),
    dim_map_of_comap_bot (comap_eq_of_left_inverse (P := N) h), d.rank_split_eq]

theorem split_replicate {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.inducedMap (ι × J) (Sub.stack A) = Sub.stack fun j => d.inducedMap ι (A j) := by
  refine eq_of_le_of_dim_le ?_ (by simp only [dim_prod, d.rank_split_eq, le_refl])
  rw [pi_eq_finset_inf_comap, pi_eq_finset_inf_comap]
  exact Finset.le_inf fun j _ =>
    ((d.inducedMap _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end DimensionPreservingMap

section SubInterval
variable {b a : M.Sub Unit} {h : b ≤ a}
def four_point_height_bound (X : (M.interval b a h).Sub ι) : M.Sub ι := dropUnit (StrictMeasuredSystem.lift X)

theorem above_inf (X Y : (M.interval b a h).Sub ι) : four_point_height_bound (X ⊓ Y) = four_point_height_bound X ⊓ four_point_height_bound Y :=
  (congrArg dropUnit (StrictMeasuredSystem.lift_inf3 X Y)).trans (drop_unit_inf _ _)

theorem above_sup (X Y : (M.interval b a h).Sub ι) : four_point_height_bound (X ⊔ Y) = four_point_height_bound X ⊔ four_point_height_bound Y :=
  (congrArg dropUnit (StrictMeasuredSystem.lift_sup2 X Y)).trans (drop_unit_sup _ _)

theorem above_top : four_point_height_bound (⊤ : (M.interval b a h).Sub ι) = a.pow ι :=
  (congrArg dropUnit StrictMeasuredSystem.lift_top3).trans (drop_unit_power_eq_pow a)

theorem above_bot : four_point_height_bound (⊥ : (M.interval b a h).Sub ι) = b.pow ι :=
  (congrArg dropUnit StrictMeasuredSystem.lift_bot2).trans (drop_unit_power_eq_pow b)

theorem interval_lift_map (t : Matrix κ ι R) (X : (M.interval b a h).Sub ι) :
    four_point_height_bound (X.map t : (M.interval b a h).Sub κ) = (four_point_height_bound X).map t ⊔ b.pow κ :=
  (congrArg dropUnit (QuotientLift.lift_map2 t X)).trans (by rw [drop_unit_sup, drop_unit_map, drop_unit_power_eq_pow]; rfl)

theorem interval_lift_comap (t : Matrix κ ι R) (X : (M.interval b a h).Sub κ) :
    four_point_height_bound (X.comap2 t : (M.interval b a h).Sub ι) = (four_point_height_bound X).comap2 t ⊓ a.pow ι :=
  (congrArg dropUnit (QuotientLift.lift_comap t X)).trans (by rw [drop_unit_inf, drop_unit_comap, drop_unit_power_eq_pow]; rfl)

theorem lower_pow_le_interval_lift (X : (M.interval b a h).Sub ι) : b.pow ι ≤ four_point_height_bound X :=
  (drop_unit_power_eq_pow b).ge.trans (drop_unit_mono (lower_power_le_lift X))

theorem interval_lift_le_upper_pow (X : (M.interval b a h).Sub ι) : four_point_height_bound X ≤ a.pow ι :=
  (drop_unit_mono (lift_le_upper_power X)).trans (drop_unit_power_eq_pow a).le

theorem dimension_eq_lift_sub_lower (X : (M.interval b a h).Sub ι) : size2 X = size2 (four_point_height_bound X) - size2 (M := M) (b.pow ι) :=
  (measure_eq_lift_sub_lower X).trans (by rw [four_point_height_bound, ← drop_unit_power_eq_pow b, QuotientLift.exists_limit_of_antitone, QuotientLift.exists_limit_of_antitone])

theorem interval_lift_interval_map (S : M.Sub ι) : four_point_height_bound (intervalMap h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show dropUnit (StrictMeasuredSystem.lift (StrictMeasuredSystem.upper_companion h (rel_ne_top _ _) (S.comap2 (selectionMatrix R fun i => (i, ()))))) = _
  rw [StrictMeasuredSystem.lift_project, drop_unit_sup, drop_unit_inf, drop_unit_comap_insert_unit, drop_unit_power_eq_pow, drop_unit_power_eq_pow]
end SubInterval

variable (C : M.DescendingFlag)
theorem combined_span_mono (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

def gradedPiece (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.inducedMap.Sub ι) : M.Sub (ι × Unit × Fin C.n) := StrictMeasuredSystem.lift X

variable {C} in
theorem lift_le_lift_iff {X Y : C.inducedMap.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := StrictMeasuredSystem.lift_le_lift_iff

variable {C} in
theorem lift_injective3 {X Y : C.inducedMap.Sub ι} (h : lift C X = lift C Y) : X = Y := StrictMeasuredSystem.lift_injective2 h

theorem lift_inf3 (X Y : C.inducedMap.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := StrictMeasuredSystem.lift_inf3 X Y

theorem lift_sup2 (X Y : C.inducedMap.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := StrictMeasuredSystem.lift_sup2 X Y

theorem lift_top3 : lift C (⊤ : C.inducedMap.Sub ι) = matrixBlock fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  StrictMeasuredSystem.lift_top3.trans (stack_power_eq_matrix_block _)

theorem lift_bot2 : lift C (⊥ : C.inducedMap.Sub ι) = matrixBlock fun j : Fin C.n => (C.c j.succ).pow ι :=
  StrictMeasuredSystem.lift_bot2.trans (stack_power_eq_matrix_block _)

theorem lift_eq_graded_piece_image (S : M.Sub ι) : lift C (C.gradedMap ι S) = matrixBlock (gradedPiece C S) := by
  ext x
  simp only [lift, DescendingFlag.mem_lift_graded_map_iff, mem_matrix_block_iff, gradedPiece]

theorem dimension_of_lift_eq_block {X : C.inducedMap.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = matrixBlock Y) :
    size2 X = ∑ j, (size2 (Y j) - size2 (M := M) ((C.c j.succ).pow ι)) :=
  (measure_eq_lift_sub_lower X).trans (by
    rw [show StrictMeasuredSystem.lift X = matrixBlock Y from h, stack_power_eq_matrix_block, measure_matrix_block, measure_matrix_block, Finset.sum_sub_distrib])

theorem dimension_inf_graded_map_blocks (S T : M.Sub ι) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, (size2 (gradedPiece C S j ⊓ gradedPiece C T j) - size2 (M := M) ((C.c j.succ).pow ι)) :=
  dimension_of_lift_eq_block C (by rw [lift_inf3, lift_eq_graded_piece_image, lift_eq_graded_piece_image, ← matrix_block_inf])

theorem rank_chain_inf_eq_sum (S T : M.Sub ι) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, size2 (intervalMap (combined_span_mono C j) ι S ⊓ intervalMap (combined_span_mono C j) ι T) := by
  rw [dimension_inf_graded_map_blocks]
  exact Finset.sum_congr rfl fun j _ => by
    rw [dimension_eq_lift_sub_lower, above_inf, interval_lift_interval_map, interval_lift_interval_map]; rfl

theorem exists_lifted_group_action {G : Type} [Group G] (a : FiniteRankModel.GroupAction2 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteRankModel.GroupAction2 G C.inducedMap, C.pushforward2.IsEquivariant a b ∧
      ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.stack fun j => C.c (f j)) =
      Sub.stack fun j => C.c (f j) := fun g f => by rw [Hom.app_pi]; simp only [h]
  obtain ⟨b, hb⟩ := SubmoduleModel.GroupAction2.exists_quotient_lift a.toGroupAction2 C.product_succ_le_product_castSucc (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (measure_eq_lift_sub_lower _).trans ((congrArg (· - _) ((congrArg size2 (hb g ι S)).trans
    (a.size2 g _ _))).trans (measure_eq_lift_sub_lower S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine lift_injective3 ((lift_eq_graded_piece_image C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (lift_eq_graded_piece_image C A).symm).trans (hb g ι _).symm)))
  simp only [app_matrix_block, gradedPiece, Hom.app_sup, Hom.app_inf, Hom.app_pow, h]
  rfl

theorem measure_graded (S : M.Sub ι) : size2 (C.gradedMap ι S) = size2 S := C.pushforward2.rank_split_eq ι S

theorem is_compl_graded_map_of_split {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.gradedMap Unit X) (C.gradedMap Unit Y) := by
  have hGradedMapSupEqTop : C.gradedMap Unit X ⊔ C.gradedMap Unit Y = ⊤ := by
    refine lift_injective3 ?_
    rw [lift_sup2, lift_eq_graded_piece_image, lift_eq_graded_piece_image, ← matrix_block_sup, lift_top3]
    refine congrArg matrixBlock (funext fun j => ?_)
    simp only [gradedPiece, pow_unit]
    refine le_antisymm (by simp [combined_span_mono C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := dim_sup_add_dim_inf (M := C.inducedMap) (C.gradedMap Unit X) (C.gradedMap Unit Y)
  have e2 := dim_sup_add_dim_inf (M := M) X Y
  rw [hGradedMapSupEqTop, measure_graded, measure_graded, ← C.pushforward2.graph_subgroup_top_eq Unit, C.pushforward2.rank_split_eq] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, dim_bot] at e2
  exact ⟨disjoint_iff.2 (eq_of_le_of_dim_le bot_le (by rw [dim_bot]; linarith)).symm,
    codisjoint_iff.2 hGradedMapSupEqTop⟩

private theorem dense_set_of_zero_atom_mass {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) : Dense {a | x.extendedGroupLaw {a} = 0} := by
  have : IsFiniteMeasure (Filtration2.jointMeasure x x) := (Filtration2.exists_joint_measure x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.extendedGroupLaw)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem chain_transfer_equiv {n n' : M.F} (h : Filtration2.IsOpposite n n') (hc : ∀ j, Filtration2.IsCellSplit n n' (C.c j)) :
    Filtration2.IsOpposite (C.gradedFiltration n) (C.gradedFiltration n') := by
  refine Filtration2.opposite_of_dense_isCompl (dense_set_of_zero_atom_mass n) fun a ha => ?_
  simp only [DescendingFlag.gradedFiltration]
  exact is_compl_graded_map_of_split C (h.isCompl_step_of_no_atom ha) fun j => (h.isCellSplit_iff _).1 (hc j) a ha
end QuotientLift

end AuxiliaryTheory
