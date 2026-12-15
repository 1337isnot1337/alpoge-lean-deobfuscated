/- Reading edition
Defines block matrix subspaces and coordinate submodules attached to a descending flag,
then proves their lattice identities and shows coordinate filtrations split opposite
filtrations into cells invariant under compatible group actions.
-/

module

public import P.Auxiliary.D.DimensionPreservingMapProperties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

private theorem inf_inf_sup_eq_of_comparable {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit2 (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.mem_step_iff_fixed.1 h (), fun h => Sub.mem_step_iff_fixed.2 fun _ => h⟩

def matrixBlock (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.stack T).comap2 (selectionMatrix R fun p : ι × J => (p.1, (), p.2))

private theorem eq_map_stack_selection (T : J → M.Sub ι) :
    matrixBlock T = (Sub.stack T).map (selectionMatrix R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.map_eq_comap_of_inverse (by rw [selection_mul_selection]; exact selection_id) (by rw [selection_mul_selection]; exact selection_id)
    _).symm

theorem mem_matrix_block_iff {T : J → M.Sub ι} {x} : x ∈ (matrixBlock T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [matrixBlock, Sub.mem_comap_reindex, Sub.mem_pi2]
  rfl

theorem matrix_block_inf (S T : J → M.Sub ι) : matrixBlock S ⊓ matrixBlock T = matrixBlock fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.val_inf, Submodule.mem_inf, mem_matrix_block_iff, forall_and]

theorem matrix_block_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : matrixBlock S ≤ matrixBlock T :=
  Sub.le_iff_pointwise.2 fun _ hx => mem_matrix_block_iff.2 fun j => Sub.le_iff_pointwise.1 (h j) (mem_matrix_block_iff.1 hx j)

theorem matrix_block_sup (S T : J → M.Sub ι) : matrixBlock S ⊔ matrixBlock T = matrixBlock fun j => S j ⊔ T j := by
  rw [eq_map_stack_selection, eq_map_stack_selection, eq_map_stack_selection, ← Sub.map_sup2, Sub.pi_sup]

theorem stack_power_eq_matrix_block (U : J → M.Sub Unit) : (Sub.stack U).rowProductSubmodule ι = matrixBlock fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_product_iff, Sub.mem_pi2, mem_matrix_block_iff, Sub.mem_step_iff_fixed]
  exact forall_comm

theorem _root_.AuxiliaryTheory.SubmoduleModel.Hom.app_matrix_block {N : SubmoduleModel.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (matrixBlock T) = matrixBlock fun j => φ.app ι (T j) := by
  rw [eq_map_stack_selection, eq_map_stack_selection, φ.mapComm, φ.app_pi]
end SubmoduleModel.Sub

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] {M : StrictMeasuredSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubmoduleModel.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_pow_iff (U : (M.exists_lattice_matrix_factorization A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, SubmoduleModel.Sub.mem_step_iff_fixed.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), SubmoduleModel.Sub.mem_step_iff_fixed.2 fun i => (H i).2⟩⟩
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
    C.four_point_height_bound (C.gradedMap ι S) = matrixBlock fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.mem_lift_graded_map_iff S x).trans mem_matrix_block_iff.symm

theorem succ_pow_le_castSucc_pow (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  pow_mono (C.combined_span_mono j)

theorem graded_inf_of_comparable {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.gradedMap ι (S ⊓ T) = C.gradedMap ι S ⊓ C.gradedMap ι T := by
  apply C.graded_lift_injective
  rw [above_inf, lift_graded_eq_matrix_block, lift_graded_eq_matrix_block, lift_graded_eq_matrix_block, matrix_block_inf]
  congr 1
  funext j
  exact inf_inf_sup_eq_of_comparable (C.succ_pow_le_castSucc_pow j) (h j.castSucc) (h j.succ)

theorem graded_pairing_of_comparable (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    Filtration2.jointMeasure (C.gradedFiltration x) (C.gradedFiltration y) = Filtration2.jointMeasure x y := by
  refine (Filtration2.jointMeasure_unique _ _ fun a b => ?_).symm
  rw [Filtration2.jointMeasure_Ici_prod_Ici]
  show val (C.gradedMap Unit (x.step a) ⊓ C.gradedMap Unit (y.step b)) = _
  rw [← C.graded_inf_of_comparable fun j => by rw [pow_unit2]; exact h j b]
  exact (C.exists_graded_map Unit).choose_spec.1 _

theorem inner_graded_of_comparable (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    pairing2 (C.gradedFiltration x) (C.gradedFiltration y) = pairing2 x y := by
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, C.graded_pairing_of_comparable x h]

open Classical in
def selectedEndpoint (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem succ_le_selected_endpoint (p) (j : Fin C.n) : C.c j.succ ≤ C.selectedEndpoint p j := by
  unfold selectedEndpoint; split_ifs <;> simp [C.combined_span_mono j]
theorem selected_endpoint_le_castSucc (p) (j : Fin C.n) : C.selectedEndpoint p j ≤ C.c j.castSucc := by
  unfold selectedEndpoint; split_ifs <;> simp [C.combined_span_mono j]
theorem selected_endpoint_of_true {p} {j : Fin C.n} (h : p j) : C.selectedEndpoint p j = C.c j.castSucc := by
  simp [selectedEndpoint, h]
theorem selected_endpoint_of_false {p} {j : Fin C.n} (h : ¬p j) : C.selectedEndpoint p j = C.c j.succ := by
  simp [selectedEndpoint, h]

def coordinateSubmodule (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.inducedMap.Sub ι :=
  StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (matrixBlock fun j => (C.selectedEndpoint p j).pow ι)

private theorem coordinateSubmodule_congr {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.coordinateSubmodule ι p = C.coordinateSubmodule ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem above_top : C.four_point_height_bound (⊤ : C.inducedMap.Sub ι) = matrixBlock fun j => (C.c j.castSucc).pow ι :=
  StrictMeasuredSystem.lift_top3.trans (stack_power_eq_matrix_block _)
theorem above_bot : C.four_point_height_bound (⊥ : C.inducedMap.Sub ι) = matrixBlock fun j => (C.c j.succ).pow ι :=
  StrictMeasuredSystem.lift_bot2.trans (stack_power_eq_matrix_block _)

theorem lift_coordinate_submodule (p : Fin C.n → Prop) :
    C.four_point_height_bound (C.coordinateSubmodule ι p) = matrixBlock fun j => (C.selectedEndpoint p j).pow ι := by
  rw [four_point_height_bound, coordinateSubmodule, StrictMeasuredSystem.lift_project, stack_power_eq_matrix_block, stack_power_eq_matrix_block, matrix_block_inf, matrix_block_sup]
  congr 1
  funext j
  rw [inf_eq_left.2 (pow_mono (C.selected_endpoint_le_castSucc p j)), sup_eq_left.2 (pow_mono (C.succ_le_selected_endpoint p j))]

theorem pow_coordinate_submodule (p : Fin C.n → Prop) : (C.coordinateSubmodule Unit p).pow ι = C.coordinateSubmodule ι p := by
  apply C.graded_lift_injective
  ext x
  rw [C.lift_coordinate_submodule, mem_matrix_block_iff]
  refine (StrictMeasuredSystem.mem_lift_pow_iff (C.coordinateSubmodule Unit p) x).trans ?_
  simp only [show StrictMeasuredSystem.lift (C.coordinateSubmodule Unit p) = _ from C.lift_coordinate_submodule p, mem_matrix_block_iff, pow_unit2, mem_step_iff_fixed]
  exact forall_comm

theorem coordinate_submodule_sup (p q : Fin C.n → Prop) :
    C.coordinateSubmodule ι p ⊔ C.coordinateSubmodule ι q = C.coordinateSubmodule ι fun j => p j ∨ q j := by
  apply C.graded_lift_injective
  rw [above_sup, lift_coordinate_submodule, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_sup]
  congr 1
  funext j
  rw [← pow_sup]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [selectedEndpoint, hp, hq, C.combined_span_mono j]

theorem coordinate_submodule_inf (p q : Fin C.n → Prop) :
    C.coordinateSubmodule ι p ⊓ C.coordinateSubmodule ι q = C.coordinateSubmodule ι fun j => p j ∧ q j := by
  apply C.graded_lift_injective
  rw [above_inf, lift_coordinate_submodule, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_inf]
  congr 1
  funext j
  rw [← pow_inf]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [selectedEndpoint, hp, hq, C.combined_span_mono j]

theorem coordinate_submodule_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.coordinateSubmodule ι p = ⊤ := by
  apply C.graded_lift_injective
  rw [lift_coordinate_submodule, above_top]
  simp [selectedEndpoint, h]
theorem coordinate_submodule_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.coordinateSubmodule ι p = ⊥ := by
  apply C.graded_lift_injective
  rw [lift_coordinate_submodule, above_bot]
  simp [selectedEndpoint, h]

theorem iSup_singleton_coordinates (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.coordinateSubmodule ι (· = j) = C.coordinateSubmodule ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.coordinate_submodule_eq_bot fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, coordinate_submodule_sup, bot_sup_eq] <;>
      exact C.coordinateSubmodule_congr fun j => by aesop

theorem graded_split_of_coordinate_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.gradedMap ι S = C.gradedMap ι S ⊓ C.coordinateSubmodule ι p ⊔ C.gradedMap ι S ⊓ C.coordinateSubmodule ι q := by
  apply C.graded_lift_injective
  rw [above_sup, above_inf, above_inf, lift_graded_eq_matrix_block, lift_coordinate_submodule, lift_coordinate_submodule, matrix_block_inf, matrix_block_inf,
    matrix_block_sup]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.selected_endpoint_of_true h, C.succ_pow_le_castSucc_pow j]

def flagCombination (v : Fin C.n → ℝ) : C.inducedMap.F := Filtration2.join2 Finset.univ (fun j => C.coordinateSubmodule Unit (· = j)) v (by
  simpa using (C.iSup_singleton_coordinates (ι := Unit) Finset.univ fun _ => True).trans
    (C.coordinate_submodule_eq_top fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem coordinate_filtration_step (v : Fin C.n → ℝ) (a : ℝ) :
    (C.flagCombination v).step a = C.coordinateSubmodule Unit fun j => a ≤ v j := by
  rw [flagCombination, Filtration2.step_finite_sup, iSup_singleton_coordinates]
  exact C.coordinateSubmodule_congr fun j => by simp

theorem pow_coordinate_filtration_step (v : Fin C.n → ℝ) (a : ℝ) :
    (powFiltration ι (C.flagCombination v)).step a = C.coordinateSubmodule ι fun j => a ≤ v j := by
  rw [powFiltration_step, coordinate_filtration_step, pow_coordinate_submodule]

theorem isCompl_coordinates_of_not_mem_range {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.coordinateSubmodule ι fun j => a ≤ v j) (C.coordinateSubmodule ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [coordinate_submodule_inf]
    exact C.coordinate_submodule_eq_bot fun j h => (e j).1 h.2 h.1
  · rw [coordinate_submodule_sup]
    exact C.coordinate_submodule_eq_top fun j => (em _).imp id fun h => (e j).2 h

theorem opposite_coordinate_filtrations (v : Fin C.n → ℝ) : Filtration2.IsOpposite (C.flagCombination v) (C.flagCombination fun j => -v j) :=
  Filtration2.opposite_of_dense_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [coordinate_filtration_step, coordinate_filtration_step]
    exact C.isCompl_coordinates_of_not_mem_range ha

theorem opposite_pow_coordinate_filtrations (v : Fin C.n → ℝ) :
    Filtration2.IsOpposite (powFiltration ι (C.flagCombination v)) (powFiltration ι (C.flagCombination fun j => -v j)) :=
  Filtration2.opposite_of_dense_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [pow_coordinate_filtration_step, pow_coordinate_filtration_step]
    exact C.isCompl_coordinates_of_not_mem_range ha

theorem graded_compatible_pow_coordinates (v : Fin C.n → ℝ) (S : M.Sub ι) :
    Filtration2.IsCellSplit (powFiltration ι (C.flagCombination v)) (powFiltration ι (C.flagCombination fun j => -v j)) (C.gradedMap ι S) := by
  rw [Filtration2.IsOpposite.isCellSplit_iff (C.opposite_pow_coordinate_filtrations v)]
  intro a _
  rw [pow_coordinate_filtration_step, pow_coordinate_filtration_step]
  exact C.graded_split_of_coordinate_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem graded_compatible_coordinates (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    Filtration2.IsCellSplit (C.flagCombination v) (C.flagCombination fun j => -v j) (C.gradedMap Unit S) := by
  rw [Filtration2.IsOpposite.isCellSplit_iff (C.opposite_coordinate_filtrations v)]
  intro a _
  rw [coordinate_filtration_step, coordinate_filtration_step]
  exact C.graded_split_of_coordinate_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem graded_eq_coordinate_filtration {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.gradedFiltration V = C.flagCombination v := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [coordinate_filtration_step]
  show C.gradedMap Unit (V.step a) = _
  apply C.graded_lift_injective
  rw [lift_graded_eq_matrix_block, lift_coordinate_submodule]
  congr 1
  funext j
  simp only [pow_unit2]
  by_cases hj : a ≤ v j
  · simp [selectedEndpoint, hj, (h₁ j).trans (V.anti hj), C.combined_span_mono j]
  · simpa [selectedEndpoint, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem action_fixes_coordinate_filtration {G : Type} [Group G] {a : GroupAction2 G M} {b : GroupAction2 G C.inducedMap}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.toFiltration3 g (C.flagCombination v) = C.flagCombination v := by
  refine Filtration2.ext (funext fun c => ?_)
  rw [GroupAction2.toFiltration_step, coordinate_filtration_step]
  apply C.graded_lift_injective
  rw [lift_coordinate_submodule, four_point_height_bound, hb, show StrictMeasuredSystem.lift (C.coordinateSubmodule Unit _) = _ from C.lift_coordinate_submodule _, SubmoduleModel.Hom.app_matrix_block]
  congr 1
  funext j
  rw [SubmoduleModel.Hom.app_pow]
  congr 1
  unfold selectedEndpoint
  split_ifs <;> exact ha g _
end FiniteRankModel.DescendingFlag

end AuxiliaryTheory
