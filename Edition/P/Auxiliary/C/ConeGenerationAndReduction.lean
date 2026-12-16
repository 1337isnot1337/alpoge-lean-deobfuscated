/- Reading edition
Proves closure and generated_induction for A.Generated and stability with finite support
for isFiniteBasic. A.reduceFiltration P commutes with operations, preserves measure,
firstMoment, norm2, and IsIntegerStep, is 1-Lipschitz, and does not decrease pairing2.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms
import P.Auxiliary.G.GeneratedClosedUnderFiniteBounds
import P.Auxiliary.G.GeneratedSubmoduleClosureCriterion
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_mem_basicSubs (A : ArithmeticModel) : (⊤ : A.M.Sub Unit) ∈ A.basicSubs := A.toEquivariantModel.top_mem_basicSubs
theorem bot_mem_basicSubs (A : ArithmeticModel) : (⊥ : A.M.Sub Unit) ∈ A.basicSubs := A.toEquivariantModel.bot_mem_basicSubs
theorem generated_of_mem {U : A.M.Sub Unit} (h : U ∈ A.basicSubs) : A.Generated U := SubmoduleModel.Generated.gen h
theorem generated_bot : A.Generated (⊥ : A.M.Sub ι) := SubmoduleModel.Generated.bot ι
theorem generated_top : A.Generated (⊤ : A.M.Sub ι) := SubmoduleModel.Generated.top ι
theorem generated_inf {S S' : A.M.Sub ι} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊓ S') := SubmoduleModel.Generated.inf h h'
theorem generated_sup {S S' : A.M.Sub ι} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊔ S') := SubmoduleModel.Generated.sup h h'
theorem generated_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (S.map t : A.M.Sub κ) := SubmoduleModel.Generated.map t h
theorem generated_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.Generated S) : A.Generated (S.comap2 t : A.M.Sub ι) :=
  SubmoduleModel.Generated.comap t h
theorem generated_inf_ker (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (kernelOnSubspace t S) :=
  generated_inf h (generated_comap _ generated_bot)
theorem generated_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Generated S) (h' : A.Generated S') : A.Generated (blockSum2 S S') :=
  SubmoduleModel.Generated.blockSum h h'
theorem generated_finite_product {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) :
    A.Generated (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) := SubmoduleModel.Generated.stack h
theorem generated_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) : A.Generated (⨅ j, S j) :=
  FiniteRankModel.generated_sInf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem generated_productSub {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : A.Generated (LocalModels.productSub U) :=
  generated_iInf fun j => generated_comap _ (h j)
theorem generated_action (g : finiteRenamingGroup CoordSlot) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated ((A.act.hom g).app ι S) := h.act2 g

theorem generated_induction {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.basicSubs, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Generated S → A.Generated S' →
      P ι S → P κ S' → P (ι ⊕ κ) (blockSum2 S S'))
    (hPerm2 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Generated S → P ι S → P κ (reindexSub e S))
    (hInjectiveMap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Generated S →
      Function.Injective g.mulVec → P ι S → P κ (integerMatrixImage g S))
    (hCut3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Generated S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (leftProjectionImage S))
    {S : A.M.Sub ι} (h : A.Generated S) : P ι S := by
  have closed : GenerationClosure fun ι _ (S : A.M.Sub ι) => A.Generated S ∧ P ι S :=
    { top := ⟨generated_top, step ⊤ A.top_mem_basicSubs⟩
      sum := fun h h' => ⟨generated_direct_sum h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨generated_map _ h.1, hPerm2 e _ h.1 h.2⟩
      injectiveImage := fun g _ hg h => ⟨generated_map _ h.1, hInjectiveMap g _ h.1 hg h.2⟩
      flat := fun h => ⟨generated_comap _ h.1, (hCut3 _ h.1 h.2).1⟩
      leftProjectionImage := fun h => ⟨generated_map _ h.1, (hCut3 _ h.1 h.2).2⟩ }
  exact (closed.of_generated (fun U hU => ⟨generated_of_mem hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem isFiniteBasic.of_finite_step_set {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Generated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.isFiniteBasic y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ generated_top, e ▸ generated_bot, hs _ e]
theorem isFiniteBasic.of_step_range_subset (hz : A.isFiniteBasic z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.isFiniteBasic y :=
  isFiniteBasic.of_finite_step_set hz.1 (Set.forall_mem_range.2 hz.2) h
theorem isFiniteBasic.zero_filtration : A.isFiniteBasic 0 :=
  isFiniteBasic.of_finite_step_set Set.finite_empty (by simp) fun a => by rw [Filtration2.zero_step]; split_ifs <;> simp
theorem isFiniteBasic.indicator2 {S : A.M.Sub Unit} (h : A.Generated S) : A.isFiniteBasic (Filtration2.indicator2 S) :=
  isFiniteBasic.of_finite_step_set (Set.finite_singleton S) (by simpa using h) fun a => by rw [Filtration2.step_indicator]; split_ifs <;> simp
theorem isFiniteBasic.smul (h : A.isFiniteBasic y) (ξ : ℝ≥0) : A.isFiniteBasic (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul']; exact isFiniteBasic.zero_filtration
  · exact h.of_step_range_subset fun a => .inr (.inr ⟨_, (Filtration2.smul_step_of_ne_zero hξ y a).symm⟩)
theorem isFiniteBasic.translate2 (h : A.isFiniteBasic y) (c : ℝ) : A.isFiniteBasic (y.translate2 c) :=
  h.of_step_range_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.truncate2 (h : A.isFiniteBasic y) (a : ℝ≥0) : A.isFiniteBasic (y.truncate2 a) :=
  h.of_step_range_subset fun b => by rw [Filtration2.step_truncate]; split_ifs <;> simp
theorem isFiniteBasic.discretize (h : A.isFiniteBasic y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.isFiniteBasic (y.discretize δ θ hδ) :=
  h.of_step_range_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.actOn (h : A.isFiniteBasic y) (g : finiteRenamingGroup CoordSlot) : A.isFiniteBasic (A.toEquivariantModel.actOn g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => generated_action g (h.2 a)⟩
theorem isFiniteBasic.box (h : A.isFiniteBasic y) (h' : A.isFiniteBasic z) : A.isFiniteBasic (y ⊞₂ z) :=
  ⟨Filtration2.merge_finite_range h.1 h'.1, Filtration2.merge_step_mem (𝒟 := {S | A.Generated S}) (fun _ => FiniteRankModel.generated_sSup)
    (fun _ => FiniteRankModel.generated_sInf) h.1 h'.1 h.2 h'.2⟩
theorem eventually_generated {S : A.M.Sub ι} (h : A.Generated S) :
    ∀ᶠ I : Finset CoordSlot in atTop, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.mono2 hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem isFiniteBasic.exists_on (h : A.isFiniteBasic y) :
    ∃ I : Finset CoordSlot, ∀ I' ⊇ I, ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset CoordSlot in atTop, ∀ S ∈ Set.range y.step, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => eventually_generated (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem step_reduce (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem reduce_smul (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y := Filtration2.map_smul2 _ _ _ ξ y
theorem reduce_translate (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.translate2 c) = (A.reduceFiltration P y).translate2 c := rfl
theorem reduce_truncate (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration P (y.truncate2 a) = (A.reduceFiltration P y).truncate2 a :=
  Filtration2.map_truncate _ _ _ a y
theorem reduce_discretize (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration P (y.discretize δ θ hδ) = (A.reduceFiltration P y).discretize δ θ hδ := rfl
theorem reduce_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : A.reduceFiltration P (A.toEquivariantModel.actOn g y) = (A.res P).actOn g (A.reduceFiltration P y) :=
  Filtration2.ext (funext fun a => A.map_renaming_eq_action P g Unit (y.step a))
theorem reduce_F_of_admissible {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  Filtration2.ext (funext fun a => A.redStep P x a h)
theorem reduce_indicator (S : A.M.Sub Unit) : A.reduceFiltration P (Filtration2.indicator2 S) = Filtration2.indicator2 (A.red P S) := Filtration2.map_indicator _ _ _ S
theorem measure_reduce (y : A.M.F) : (A.reduceFiltration P y).marginalMeasure = y.marginalMeasure := Filtration2.distribution_map _ _ _ y
theorem degree_reduce (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment := Filtration2.firstMoment_map2 _ _ _ y
theorem norm_reduce (y : A.M.F) : norm2 (A.reduceFiltration P y) = norm2 y := (Filtration2.inner_le_map_and_norm_map _ _ _ y y).2
theorem lipschitz_reduce : LipschitzWith 1 (A.reduceFiltration P) := Filtration2.lipschitz_map _ (A.dim_red P) (A.reduction_top P)
theorem inner_le_inner_reduce (y z : A.M.F) : pairing2 y z ≤ pairing2 (A.reduceFiltration P y) (A.reduceFiltration P z) := (Filtration2.inner_le_map_and_norm_map _ _ _ y z).1
theorem bounded_by_reduce {y : A.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) : LocalModels.IsIntegerStep (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.reduction_top P),
    (congrArg (A.red P) h.2.2).trans (Filtration2.map_bot_of_val_eq _ (A.dim_red P))⟩

end ArithmeticModel
end AuxiliaryTheory
