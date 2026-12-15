/- Reading edition
Constructs filtrations from weighted graded coordinates, establishes complementarity for
opposite weights, and proves inner product preservation under chain comparability and
invariance under compatible group actions.
-/

module

public import P.Auxiliary.T.TransfersChainsAndIntervalQuotients

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit2 (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => mem_step_iff_fixed.trans ⟨fun h => h (), fun h _ => h⟩

def matrixBlock (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.stack T).comap2 (selectionMatrix R fun p : ι × J => (p.1, (), p.2))

theorem mem_matrix_block_iff {T : J → M.Sub ι} {x} : x ∈ (matrixBlock T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  mem_comap_reindex.trans mem_pi2

theorem matrix_block_inf (S T : J → M.Sub ι) : matrixBlock S ⊓ matrixBlock T = matrixBlock fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [val_inf, Submodule.mem_inf, mem_matrix_block_iff, forall_and]

theorem matrix_block_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : matrixBlock S ≤ matrixBlock T := comap_mono2 _ (pi_mono2 h)

theorem matrix_block_sup (S T : J → M.Sub ι) : matrixBlock S ⊔ matrixBlock T = matrixBlock fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (matrix_block_mono fun _ => le_sup_left) (matrix_block_mono fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_matrix_block_iff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, mem_matrix_block_iff.2 ha, fun p => b p.2.2 p.1, mem_matrix_block_iff.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem stack_power_eq_matrix_block (U : J → M.Sub Unit) : (Sub.stack U).importedIteratedJumpAckermannBound ι = matrixBlock fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [mem_replicate_iff, mem_pi2, mem_matrix_block_iff, mem_step_iff_fixed]
    exact forall_comm

theorem _root_.AuxiliaryTheory.SubmoduleModel.Hom.app_matrix_block {N : SubmoduleModel.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (matrixBlock T) = matrixBlock fun j => φ.app ι (T j) := by
  rw [matrixBlock, φ.comapComm, φ.app_pi, matrixBlock]
end SubmoduleModel.Sub

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] {M : StrictMeasuredSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubmoduleModel.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_pow_iff (U : (M.exists_lattice_matrix_factorization A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, SubmoduleModel.Sub.mem_step_iff_fixed.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), SubmoduleModel.Sub.mem_step_iff_fixed.2 fun i => (hx i).2⟩⟩
end StrictMeasuredSystem

namespace FiniteRankModel.DescendingFlag
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) {ι : Type} [Fintype ι]
open SubmoduleModel.Sub MetricCone

def four_point_height_bound (S : C.inducedMap.Sub ι) : M.Sub (ι × Unit × Fin C.n) := StrictMeasuredSystem.lift S
theorem graded_lift_le_iff {S T : C.inducedMap.Sub ι} : C.four_point_height_bound S ≤ C.four_point_height_bound T ↔ S ≤ T := StrictMeasuredSystem.lift_le_lift_iff
theorem graded_lift_injective : Function.Injective (C.four_point_height_bound (ι := ι)) := StrictMeasuredSystem.lift_injective2
theorem above_inf (S T : C.inducedMap.Sub ι) : C.four_point_height_bound (S ⊓ T) = C.four_point_height_bound S ⊓ C.four_point_height_bound T := StrictMeasuredSystem.lift_inf3 S T
theorem above_sup (S T : C.inducedMap.Sub ι) : C.four_point_height_bound (S ⊔ T) = C.four_point_height_bound S ⊔ C.four_point_height_bound T := StrictMeasuredSystem.lift_sup2 S T

theorem lift_graded_eq_matrix_block (S : M.Sub ι) :
    C.four_point_height_bound (C.gradedMap ι S) = matrixBlock fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  SubmoduleModel.Sub.ext fun x => (C.mem_lift_graded_map_iff S x).trans mem_matrix_block_iff.symm

theorem succ_pow_le_castSucc_pow (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := pow_mono (C.combined_span_mono j)

theorem graded_inf_of_comparable {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.gradedMap ι (S ⊓ T) = C.gradedMap ι S ⊓ C.gradedMap ι T := by
  refine C.graded_lift_injective ?_
  rw [above_inf, lift_graded_eq_matrix_block, lift_graded_eq_matrix_block, lift_graded_eq_matrix_block, matrix_block_inf]
  refine congrArg matrixBlock (funext fun j => ?_)
  have l := C.succ_pow_le_castSucc_pow (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem graded_pairing_of_comparable (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    Filtration2.jointMeasure (C.gradedFiltration x) (C.gradedFiltration y) = Filtration2.jointMeasure x y :=
  Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [Filtration2.jointMeasure_Ici_prod_Ici]
    exact (C.pushforward2.rank_split_eq Unit _).symm.trans
      (congrArg size2 (C.graded_inf_of_comparable fun j => by rw [pow_unit2]; exact h j b))

theorem inner_graded_of_comparable (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    pairing2 (C.gradedFiltration x) (C.gradedFiltration y) = pairing2 x y := by rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, C.graded_pairing_of_comparable x h]

open Classical in
def selectedEndpoint (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem succ_le_selected_endpoint (p) (j : Fin C.n) : C.c j.succ ≤ C.selectedEndpoint p j := by
  rw [selectedEndpoint]; split_ifs; exacts [C.combined_span_mono j, le_rfl]
theorem selected_endpoint_le_castSucc (p) (j : Fin C.n) : C.selectedEndpoint p j ≤ C.c j.castSucc := by
  rw [selectedEndpoint]; split_ifs; exacts [le_rfl, C.combined_span_mono j]
theorem selected_endpoint_of_true {p} {j : Fin C.n} (h : p j) : C.selectedEndpoint p j = C.c j.castSucc := ite_eq_left h
theorem selected_endpoint_of_false {p} {j : Fin C.n} (h : ¬p j) : C.selectedEndpoint p j = C.c j.succ := ite_eq_right h

def coordinateSubmodule (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.inducedMap.Sub ι :=
  StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (matrixBlock fun j => (C.selectedEndpoint p j).pow ι)

theorem above_top : C.four_point_height_bound (⊤ : C.inducedMap.Sub ι) = matrixBlock fun j => (C.c j.castSucc).pow ι :=
  StrictMeasuredSystem.lift_top3.trans (stack_power_eq_matrix_block _)
theorem above_bot : C.four_point_height_bound (⊥ : C.inducedMap.Sub ι) = matrixBlock fun j => (C.c j.succ).pow ι :=
  StrictMeasuredSystem.lift_bot2.trans (stack_power_eq_matrix_block _)

theorem lift_coordinate_submodule (p : Fin C.n → Prop) : C.four_point_height_bound (C.coordinateSubmodule ι p) = matrixBlock fun j => (C.selectedEndpoint p j).pow ι := by
  refine (StrictMeasuredSystem.lift_project _).trans ?_
  rw [stack_power_eq_matrix_block, stack_power_eq_matrix_block, inf_eq_left.2 (matrix_block_mono fun j => pow_mono (C.selected_endpoint_le_castSucc p j)),
    sup_eq_left.2 (matrix_block_mono fun j => pow_mono (C.succ_le_selected_endpoint p j))]

theorem pow_coordinate_submodule (p : Fin C.n → Prop) : (C.coordinateSubmodule Unit p).pow ι = C.coordinateSubmodule ι p := by
  refine C.graded_lift_injective (SubmoduleModel.Sub.ext fun x => (StrictMeasuredSystem.mem_lift_pow_iff _ x).trans ?_)
  change (∀ i, _ ∈ (C.four_point_height_bound (C.coordinateSubmodule Unit p)).1) ↔ _
  simp only [lift_coordinate_submodule, mem_matrix_block_iff, mem_step_iff_fixed, forall_const]
  exact forall_comm

theorem coordinate_submodule_sup (p q : Fin C.n → Prop) : C.coordinateSubmodule ι p ⊔ C.coordinateSubmodule ι q = C.coordinateSubmodule ι fun j => p j ∨ q j := by
  refine C.graded_lift_injective ?_
  rw [above_sup, lift_coordinate_submodule, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_sup]
  refine congrArg matrixBlock (funext fun j => ?_)
  rw [← pow_sup]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [selectedEndpoint, hp, hq, C.combined_span_mono j]

theorem coordinate_submodule_inf (p q : Fin C.n → Prop) : C.coordinateSubmodule ι p ⊓ C.coordinateSubmodule ι q = C.coordinateSubmodule ι fun j => p j ∧ q j := by
  refine C.graded_lift_injective ?_
  rw [above_inf, lift_coordinate_submodule, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_inf]
  refine congrArg matrixBlock (funext fun j => ?_)
  rw [← pow_inf]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [selectedEndpoint, hp, hq, C.combined_span_mono j]

theorem coordinate_submodule_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.coordinateSubmodule ι p = ⊤ :=
  C.graded_lift_injective (by simp only [lift_coordinate_submodule, above_top, C.selected_endpoint_of_true (h _)])
theorem coordinate_submodule_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.coordinateSubmodule ι p = ⊥ :=
  C.graded_lift_injective (by simp only [lift_coordinate_submodule, above_bot, C.selected_endpoint_of_false (h _)])

theorem iSup_singleton_coordinates (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.coordinateSubmodule ι (· = j) = C.coordinateSubmodule ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.coordinate_submodule_eq_bot]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, coordinate_submodule_sup]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem graded_split_of_coordinate_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.gradedMap ι S = C.gradedMap ι S ⊓ C.coordinateSubmodule ι p ⊔ C.gradedMap ι S ⊓ C.coordinateSubmodule ι q := by
  refine le_antisymm (C.graded_lift_le_iff.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [above_sup, above_inf, above_inf, lift_graded_eq_matrix_block, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_inf, matrix_block_inf, matrix_block_sup]
  refine matrix_block_mono fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.succ_pow_le_castSucc_pow j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.selected_endpoint_of_true e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.selected_endpoint_of_true e]))

def coordinateFiltration2 (v : Fin C.n → ℝ) : C.inducedMap.F := Filtration2.join2 Finset.univ (fun j => C.coordinateSubmodule Unit (· = j)) v (by
  simpa [C.coordinate_submodule_eq_top] using C.iSup_singleton_coordinates (ι := Unit) Finset.univ fun _ => True)

theorem coordinate_filtration_step (v : Fin C.n → ℝ) (a : ℝ) : (C.coordinateFiltration2 v).step a = C.coordinateSubmodule Unit fun j => a ≤ v j := by
  rw [coordinateFiltration2, Filtration2.step_finite_sup, iSup_singleton_coordinates]; simp

theorem pow_coordinate_filtration_step (v : Fin C.n → ℝ) (a : ℝ) : (powFiltration ι (C.coordinateFiltration2 v)).step a = C.coordinateSubmodule ι fun j => a ≤ v j := by
  rw [powFiltration_step, coordinate_filtration_step, pow_coordinate_submodule]

theorem isCompl_coordinates_of_not_mem_range {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.coordinateSubmodule ι fun j => a ≤ v j) (C.coordinateSubmodule ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, coordinate_submodule_inf]
    exact C.coordinate_submodule_eq_bot fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, coordinate_submodule_sup]
    exact C.coordinate_submodule_eq_top fun j => (le_total a (v j)).imp_right neg_le_neg

theorem opposite_coordinate_filtrations (v : Fin C.n → ℝ) : Filtration2.IsOpposite (C.coordinateFiltration2 v) (C.coordinateFiltration2 fun j => -v j) :=
  Filtration2.opposite_of_dense_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [coordinate_filtration_step, coordinate_filtration_step]; exact C.isCompl_coordinates_of_not_mem_range ha

theorem opposite_pow_coordinate_filtrations (v : Fin C.n → ℝ) : Filtration2.IsOpposite (powFiltration ι (C.coordinateFiltration2 v)) (powFiltration ι (C.coordinateFiltration2 fun j => -v j)) :=
  Filtration2.opposite_of_dense_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [pow_coordinate_filtration_step, pow_coordinate_filtration_step]; exact C.isCompl_coordinates_of_not_mem_range ha

theorem graded_compatible_pow_coordinates (v : Fin C.n → ℝ) (S : M.Sub ι) :
    Filtration2.IsCellSplit (powFiltration ι (C.coordinateFiltration2 v)) (powFiltration ι (C.coordinateFiltration2 fun j => -v j)) (C.gradedMap ι S) :=
  ((C.opposite_pow_coordinate_filtrations v).isCellSplit_iff _).2 fun a _ => by
    rw [pow_coordinate_filtration_step, pow_coordinate_filtration_step]
    exact C.graded_split_of_coordinate_cover S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem graded_compatible_coordinates (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    Filtration2.IsCellSplit (C.coordinateFiltration2 v) (C.coordinateFiltration2 fun j => -v j) (C.gradedMap Unit S) :=
  ((C.opposite_coordinate_filtrations v).isCellSplit_iff _).2 fun a _ => by
    rw [coordinate_filtration_step, coordinate_filtration_step]
    exact C.graded_split_of_coordinate_cover S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem graded_eq_coordinate_filtration {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.gradedFiltration V = C.coordinateFiltration2 v := by
  refine Filtration2.ext (funext fun a => C.graded_lift_injective ?_)
  rw [coordinate_filtration_step, lift_coordinate_submodule]
  refine (C.lift_graded_eq_matrix_block _).trans (congrArg matrixBlock (funext fun j => ?_))
  simp only [pow_unit2]
  rcases le_or_gt a (v j) with e | e
  · rw [C.selected_endpoint_of_true e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.combined_span_mono j)]
  · rw [C.selected_endpoint_of_false e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem action_fixes_coordinate_filtration {G : Type} [Group G] {a : GroupAction2 G M} {b : GroupAction2 G C.inducedMap}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.toFiltration3 g (C.coordinateFiltration2 v) = C.coordinateFiltration2 v := by
  refine Filtration2.ext (funext fun t => C.graded_lift_injective ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.four_point_height_bound _) = C.four_point_height_bound _
  rw [coordinate_filtration_step, lift_coordinate_submodule, SubmoduleModel.Hom.app_matrix_block]
  refine congrArg matrixBlock (funext fun j => ?_)
  rw [SubmoduleModel.Hom.app_pow, selectedEndpoint, apply_ite ((a.hom g).app Unit), ha, ha]
end FiniteRankModel.DescendingFlag

end AuxiliaryTheory
