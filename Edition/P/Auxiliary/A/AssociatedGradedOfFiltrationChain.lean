/- Reading edition
Constructs the associated graded system of a decreasing chain by clamping subspaces
between consecutive levels, proving dimension formulas and lattice and matrix
compatibility, and assembling a dimension-preserving graded map.
-/

module
public import P.Auxiliary.D.DimensionTheoryConstructions
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem measure_stack {J : Type} [Fintype J] (X : J → M.Sub ι) :
    size2 (M := M) (SubmoduleModel.Sub.stack X) = ∑ j, size2 (X j) := dim_prod X

theorem measure_comap_equiv (e : κ ≃ ι) (X : M.Sub κ) : size2 (M := M) (X.comap2 (selectionMatrix R e)) = size2 X := by
  have hm : (X.comap2 (selectionMatrix R e)).map (selectionMatrix R e) = X := SubmoduleModel.Sub.ext fun y => by
    rw [mem_map_reindex]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ mem_comap_reindex.1 hx, fun hy => ⟨_, mem_comap_reindex.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).comap2 (selectionMatrix R e) = ⊥ := SubmoduleModel.Sub.ext fun x => by
    rw [mem_comap_reindex, val_bot2, val_bot2, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [dim_eq_map_add_ker (selectionMatrix R e) (X.comap2 (selectionMatrix R e)), hm, hk, inf_bot_eq, dim_bot, add_zero]

namespace DescendingFlag
variable (C : M.DescendingFlag)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleModel.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleModel.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := pow_mono (C.anti j.castSucc_le_succ)

def leadingCoefficientSpace (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_interval_projection (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.leadingCoefficientSpace j S := le_sup_right
theorem interval_projection_le_up (j : Fin C.n) (S : M.Sub ι) : C.leadingCoefficientSpace j S ≤ C.up ι j := sup_le inf_le_right (C.low_le_up j)
theorem cell_mono_ae (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.leadingCoefficientSpace j S ≤ C.leadingCoefficientSpace j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem interval_projection_eq_self {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.leadingCoefficientSpace j S = S := by rw [leadingCoefficientSpace, inf_eq_left.2 h', sup_eq_left.2 h]
theorem interval_projection_idempotent (j : Fin C.n) (S : M.Sub ι) : C.leadingCoefficientSpace j (C.leadingCoefficientSpace j S) = C.leadingCoefficientSpace j S := C.interval_projection_eq_self (C.low_le_interval_projection j S) (C.interval_projection_le_up j S)
theorem interval_projection_eq_up {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.leadingCoefficientSpace j S = C.up ι j := by rw [leadingCoefficientSpace, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem interval_projection_eq_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.leadingCoefficientSpace j S = C.low ι j := by rw [leadingCoefficientSpace, sup_eq_right.2 (inf_le_left.trans h)]
theorem measure_interval_projection_sub_low (j : Fin C.n) (S : M.Sub ι) :
    size2 (C.leadingCoefficientSpace j S) - size2 (C.low ι j) = size2 (S ⊓ C.up ι j) - size2 (S ⊓ C.low ι j) := by
  have := dim_sup_add_dim_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le_up j)] at this
  rw [leadingCoefficientSpace]; linarith

abbrev UpperStack : Type u := (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc).1
def weightLevelSet (ι : Type) : (ι → C.UpperStack) →ₗ[R] (ι → C.inducedMap.W) :=
  LinearMap.compLeft ((SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def matrixBlock (ι : Type) (j : Fin C.n) : (ι → C.UpperStack) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem quotient_map_surjective2 : Function.Surjective (C.weightLevelSet ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem matrix_block_mem_up (x : ι → C.UpperStack) (j : Fin C.n) : C.matrixBlock ι j x ∈ (C.up ι j).1 := mem_step_iff_fixed.2 fun i => mem_pi2.1 (x i).2 j
theorem exists_representative_of_blocks (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.matrixBlock ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, mem_pi2.2 fun j => mem_step_iff_fixed.1 (hy j) i⟩, fun _ => rfl⟩
theorem quotient_eq_iff_block_sub_mem_low (x x' : ι → C.UpperStack) :
    C.weightLevelSet ι x = C.weightLevelSet ι x' ↔ ∀ j, C.matrixBlock ι j x - C.matrixBlock ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine mem_step_iff_fixed.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact mem_pi2.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (mem_pi2.2 fun j => mem_step_iff_fixed.1 (h j) i)
omit [Fintype κ] in
theorem quotient_matrix_action (t : Matrix κ ι R) (x : ι → C.UpperStack) : C.weightLevelSet κ (act2 C.UpperStack t x) = act2 C.inducedMap.W t (C.weightLevelSet ι x) := by
  funext k
  change Submodule.Quotient.mk (act2 C.UpperStack t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [arithmeticAction_apply, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem matrix_block_action (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.UpperStack) :
    C.matrixBlock κ j (act2 C.UpperStack t x) = act2 M.W t (C.matrixBlock ι j x) := by
  funext k; simp [matrixBlock, arithmeticAction_apply, Finset.sum_apply]

def gradedSubmodule (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.inducedMap.W) :=
  (⨅ j, (C.leadingCoefficientSpace j (S j)).1.comap (C.matrixBlock ι j)).map (C.weightLevelSet ι)
theorem quotient_mem_graded_submodule_iff (S : Fin C.n → M.Sub ι) (x : ι → C.UpperStack) :
    C.weightLevelSet ι x ∈ C.gradedSubmodule S ↔ ∀ j, C.matrixBlock ι j x ∈ (C.leadingCoefficientSpace j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.leadingCoefficientSpace j (S j)).1.sub_mem hy (C.low_le_interval_projection j (S j) ((C.quotient_eq_iff_block_sub_mem_low y x).1 e j))
  simpa only [sub_sub_cancel] using this
def stepIndex (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem lift_graded_submodule_eq_stack_comap (S : Fin C.n → M.Sub ι) : SubmoduleModel.quotientLift _ _ (C.gradedSubmodule S) =
    ((SubmoduleModel.Sub.stack fun j => C.leadingCoefficientSpace j (S j)).comap2 (selectionMatrix R (C.stepIndex ι))).1 := by
  ext x
  rw [mem_comap_reindex, mem_pi2]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.quotient_mem_graded_submodule_iff S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_pi2.2 fun j => mem_step_iff_fixed.1 (C.interval_projection_le_up j (S j) (h j)) i
    exact ⟨hu, (C.quotient_mem_graded_submodule_iff S fun i => ⟨_, hu i⟩).2 h⟩
theorem graded_submodule_mem (S : Fin C.n → M.Sub ι) : C.gradedSubmodule S ∈ C.inducedMap.D ι := by
  have := ((SubmoduleModel.Sub.stack fun j => C.leadingCoefficientSpace j (S j)).comap2 (selectionMatrix R (C.stepIndex ι))).2
  rw [← C.lift_graded_submodule_eq_stack_comap] at this
  exact this
def gradedFamily (S : Fin C.n → M.Sub ι) : C.inducedMap.Sub ι := ⟨C.gradedSubmodule S, C.graded_submodule_mem S⟩
theorem quotient_mem_graded_family_iff {S : Fin C.n → M.Sub ι} {x : ι → C.UpperStack} :
    C.weightLevelSet ι x ∈ (C.gradedFamily S).1 ↔ ∀ j, C.matrixBlock ι j x ∈ (C.leadingCoefficientSpace j (S j)).1 := C.quotient_mem_graded_submodule_iff S x
theorem le_of_quotient_mem {A B : C.inducedMap.Sub ι} (h : ∀ x, C.weightLevelSet ι x ∈ A.1 → C.weightLevelSet ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.quotient_map_surjective2 y
  exact h x hy
theorem ext_of_quotient_mem_iff {A B : C.inducedMap.Sub ι} (h : ∀ x, C.weightLevelSet ι x ∈ A.1 ↔ C.weightLevelSet ι x ∈ B.1) : A = B := le_antisymm (C.le_of_quotient_mem fun x => (h x).1) (C.le_of_quotient_mem fun x => (h x).2)

theorem graded_family_le_of_projection_le {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.leadingCoefficientSpace j (S j) ≤ C.leadingCoefficientSpace j (S' j)) :
    C.gradedFamily S ≤ C.gradedFamily S' := C.le_of_quotient_mem fun _ hx => C.quotient_mem_graded_family_iff.2 fun j => h j (C.quotient_mem_graded_family_iff.1 hx j)
theorem graded_family_eq_of_projection_eq {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.leadingCoefficientSpace j (S j) = C.leadingCoefficientSpace j (S' j)) :
    C.gradedFamily S = C.gradedFamily S' := le_antisymm (C.graded_family_le_of_projection_le fun j => (h j).le) (C.graded_family_le_of_projection_le fun j => (h j).ge)
theorem graded_family_projection (S : Fin C.n → M.Sub ι) : C.gradedFamily (fun j => C.leadingCoefficientSpace j (S j)) = C.gradedFamily S := C.graded_family_eq_of_projection_eq fun j => C.interval_projection_idempotent j (S j)
theorem graded_family_eq_top {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.gradedFamily S = ⊤ := top_le_iff.1 <| C.le_of_quotient_mem fun x _ => C.quotient_mem_graded_family_iff.2 fun j => by
  rw [C.interval_projection_eq_up (h j)]; exact C.matrix_block_mem_up x j
theorem graded_family_eq_bot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.gradedFamily S = ⊥ := le_bot_iff.1 <| C.le_of_quotient_mem fun x hx => by
  have e := (C.quotient_eq_iff_block_sub_mem_low x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.interval_projection_eq_low (h j)]; exact C.quotient_mem_graded_family_iff.1 hx j
  show C.weightLevelSet ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem lift_gradedFamily_eq_comap (S : Fin C.n → M.Sub ι) :
    StrictMeasuredSystem.lift (C.gradedFamily S) = (SubmoduleModel.Sub.stack fun j => C.leadingCoefficientSpace j (S j)).comap2 (selectionMatrix R (C.stepIndex ι)) :=
  Subtype.ext (C.lift_graded_submodule_eq_stack_comap S)
private theorem dim_lift_gradedFamily (S : Fin C.n → M.Sub ι) :
    size2 (M := M) (StrictMeasuredSystem.lift (C.gradedFamily S)) = ∑ j, size2 (C.leadingCoefficientSpace j (S j)) := by
  rw [C.lift_gradedFamily_eq_comap, measure_comap_equiv, measure_stack]

theorem graded_eq_constant_family (S : M.Sub ι) : C.gradedMap ι S = C.gradedFamily fun _ => S := by
  refine StrictMeasuredSystem.lift_injective2 ((SubmoduleModel.Sub.ext fun x => ?_).trans (C.lift_gradedFamily_eq_comap _).symm)
  rw [C.mem_lift_graded_map_iff, mem_comap_reindex, mem_pi2]
  exact Iff.rfl

theorem measure_graded_family (S : Fin C.n → M.Sub ι) :
    size2 (M := C.inducedMap) (C.gradedFamily S) = ∑ j, (size2 (C.leadingCoefficientSpace j (S j)) - size2 (C.low ι j)) := by
  have hl : ∀ j, C.leadingCoefficientSpace j ⊥ = C.low ι j := fun j => C.interval_projection_eq_low bot_le
  have h0 : size2 (M := M) (StrictMeasuredSystem.lift (⊥ : C.inducedMap.Sub ι)) = ∑ j, size2 (C.low ι j) := by
    rw [← C.graded_family_eq_bot (S := fun _ => ⊥) fun _ => bot_le, C.dim_lift_gradedFamily]; simp only [hl]
  have h1 : size2 (M := C.inducedMap) (C.gradedFamily S) = (M.rel (StrictMeasuredSystem.lift (C.gradedFamily S)) (StrictMeasuredSystem.lift (⊥ : C.inducedMap.Sub
      ι))).toReal := by
    exact (StrictMeasuredSystem.dimension_eq_rel_lift_bot (C.gradedFamily S)).trans
      (congrArg (fun X => (M.rel (StrictMeasuredSystem.lift (C.gradedFamily S)) X).toReal) StrictMeasuredSystem.lift_bot2.symm)
  have e : size2 (M := M) (StrictMeasuredSystem.lift (C.gradedFamily S)) =
      (M.rel (StrictMeasuredSystem.lift (C.gradedFamily S)) (StrictMeasuredSystem.lift (⊥ : C.inducedMap.Sub ι))).toReal + size2 (M := M) (StrictMeasuredSystem.lift (⊥
          : C.inducedMap.Sub ι)) := by
    rw [size2, size2, M.rel_add bot_le (StrictMeasuredSystem.lift_le_lift_iff.2 (bot_le : ⊥ ≤ C.gradedFamily S)),
      ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]
  rw [Finset.sum_sub_distrib, ← C.dim_lift_gradedFamily]; linarith

theorem graded_family_inf (S S' : Fin C.n → M.Sub ι) :
    C.gradedFamily S ⊓ C.gradedFamily S' = C.gradedFamily fun j => C.leadingCoefficientSpace j (S j) ⊓ C.leadingCoefficientSpace j (S' j) := C.ext_of_quotient_mem_iff fun x => by
  rw [val_inf, Submodule.mem_inf, C.quotient_mem_graded_family_iff, C.quotient_mem_graded_family_iff, C.quotient_mem_graded_family_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.interval_projection_eq_self (le_inf (C.low_le_interval_projection j _) (C.low_le_interval_projection j _)) (inf_le_left.trans
      (C.interval_projection_le_up j _)),
    val_inf, Submodule.mem_inf]

theorem graded_family_sup (S S' : Fin C.n → M.Sub ι) :
    C.gradedFamily S ⊔ C.gradedFamily S' = C.gradedFamily fun j => C.leadingCoefficientSpace j (S j) ⊔ C.leadingCoefficientSpace j (S' j) := by
  have hc : ∀ j, C.leadingCoefficientSpace j (C.leadingCoefficientSpace j (S j) ⊔ C.leadingCoefficientSpace j (S' j)) = C.leadingCoefficientSpace j (S j) ⊔ C.leadingCoefficientSpace j (S'
      j) := fun j =>
    C.interval_projection_eq_self (le_sup_of_le_left (C.low_le_interval_projection j _)) (sup_le (C.interval_projection_le_up j _)
        (C.interval_projection_le_up j _))
  refine le_antisymm (sup_le (C.graded_family_le_of_projection_le fun j => ?_) (C.graded_family_le_of_projection_le fun j => ?_)) (C.le_of_quotient_mem
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.matrixBlock ι j x ∈ (C.leadingCoefficientSpace j (S j)).1 ⊔ (C.leadingCoefficientSpace j (S' j)).1 := fun j => by
    rw [← val_sup, ← hc]; exact C.quotient_mem_graded_family_iff.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.exists_representative_of_blocks a fun j => C.interval_projection_le_up j _ (ha j)
  obtain ⟨z, hz⟩ := C.exists_representative_of_blocks b fun j => C.interval_projection_le_up j _ (hb j)
  have : C.weightLevelSet ι x = C.weightLevelSet ι (y + z) := (C.quotient_eq_iff_block_sub_mem_low _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, val_sup]
  exact Submodule.add_mem_sup (C.quotient_mem_graded_family_iff.2 fun j => by rw [hy]; exact ha j)
    (C.quotient_mem_graded_family_iff.2 fun j => by rw [hz]; exact hb j)

theorem map_graded_family (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.gradedFamily S).map t = C.gradedFamily fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.leadingCoefficientSpace j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [leadingCoefficientSpace, inf_eq_left.2 ((map_mono2 t inf_le_right).trans (map_pow_le t _))]
  refine C.ext_of_quotient_mem_iff fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.quotient_map_surjective2 z
    rw [← C.quotient_matrix_action, C.quotient_eq_iff_block_sub_mem_low] at e
    refine C.quotient_mem_graded_family_iff.2 fun j => ?_
    rw [hc]
    have le : (C.leadingCoefficientSpace j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [leadingCoefficientSpace, SubmoduleModel.Sub.map_sup2]; exact sup_le_sup_left (map_pow_le t _) _
    have h1 : C.matrixBlock κ j (act2 C.UpperStack t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.matrix_block_action]; exact le ⟨_, C.quotient_mem_graded_family_iff.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.matrixBlock κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← val_sup, ← hc]; exact C.quotient_mem_graded_family_iff.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw targetCoeffs using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.exists_representative_of_blocks w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.weightLevelSet ι x, C.quotient_mem_graded_family_iff.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.leadingCoefficientSpace j (S j)) (hw j)
    · rw [← C.quotient_matrix_action, C.quotient_eq_iff_block_sub_mem_low]; intro j
      rw [C.matrix_block_action, hx, targetCoeffs, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem comap_graded_family (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.gradedFamily S).comap2 t = C.gradedFamily fun j => (C.leadingCoefficientSpace j (S j)).comap2 t := by
  have hc : ∀ j, C.leadingCoefficientSpace j ((C.leadingCoefficientSpace j (S j)).comap2 t) = (C.leadingCoefficientSpace j (S
      j)).comap2 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (map_le_iff_le_comap2.1 ((map_pow_le t _).trans (C.low_le_interval_projection j _))) (C.low_le_up
        j))
  refine C.ext_of_quotient_mem_iff fun x => ?_
  rw [mem_comap2, ← C.quotient_matrix_action, C.quotient_mem_graded_family_iff, C.quotient_mem_graded_family_iff]
  refine forall_congr' fun j => ?_
  rw [hc, val_inf, Submodule.mem_inf, C.matrix_block_action]
  exact ⟨fun h => ⟨h, C.matrix_block_mem_up x j⟩, fun h => h.1⟩

theorem interval_projection_block_sum (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.leadingCoefficientSpace j (S.blockSum T) = (C.leadingCoefficientSpace j S).blockSum (C.leadingCoefficientSpace j T) := by
  simp only [leadingCoefficientSpace, up, low, SubmoduleModel.Sub.pow_sum_eq_block_sum, SubmoduleModel.Sub.prod_inf_prod, SubmoduleModel.Sub.prod_sup]

def gradedTransformation : DimensionPreservingMap M C.inducedMap where
  inducedMap ι _ := C.gradedMap ι
  rank_split_eq ι _ := (C.exists_graded_map ι).choose_spec.1
  graph_subgroup_top_eq ι _ := (C.exists_graded_map ι).choose_spec.2.1
  map_le t A := by
    rw [graded_eq_constant_family, graded_eq_constant_family, map_graded_family]
    exact C.graded_family_le_of_projection_le fun j => C.cell_mono_ae j (map_mono2 t inf_le_left)
  le_comap t B := by
    rw [graded_eq_constant_family, graded_eq_constant_family, comap_graded_family]
    refine C.graded_family_le_of_projection_le fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff_le_comap2.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((map_mono2 t inf_le_left).trans (map_comap_le2 t B))
      ((map_mono2 t inf_le_right).trans (map_pow_le t _)))
  split_sum A B := C.ext_of_quotient_mem_iff fun x => by
    rw [graded_eq_constant_family, graded_eq_constant_family, graded_eq_constant_family, mem_prod2, quotient_mem_graded_family_iff]
    simp only [interval_projection_block_sum, mem_prod2, forall_and]
    exact and_congr (C.quotient_mem_graded_family_iff (x := fun i => x (.inl i))).symm (C.quotient_mem_graded_family_iff (x := fun i => x
        (.inr i))).symm

theorem measure_graded (S : M.Sub ι) : size2 (M := C.inducedMap) (C.gradedMap ι S) = size2 S := (C.exists_graded_map ι).choose_spec.1 S
theorem graded_top : C.gradedMap ι ⊤ = ⊤ := (C.exists_graded_map ι).choose_spec.2.1
theorem graded_bot : C.gradedMap ι ⊥ = ⊥ := by rw [graded_eq_constant_family]; exact C.graded_family_eq_bot fun _ => bot_le
theorem graded_mass_eq : C.inducedMap.mass2 = M.mass2 := by
  show size2 (⊤ : C.inducedMap.Sub Unit) = size2 (⊤ : M.Sub Unit)
  rw [← C.graded_top, C.measure_graded]

end DescendingFlag
end FiniteRankModel
end AuxiliaryTheory
