/- Reading edition
Shows approximable families form a complete lattice whose growth valuation is modular and
strictly monotone, giving a complete valued lattice, and embeds constant families via a
bounded lattice homomorphism.
-/

module
public import P.Auxiliary.A.ApproximableFamiliesOverProjectiveLine
import P.Auxiliary.A.ApproximableFamilyCompleteLattice
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ApproximableFamily
theorem exists_isLUB3 (S : Set (ApproximableFamily Λ M)) : ∃ b, IsLUB S b := SupremumConstruction.exists_lub_directed S
instance : SupSet (ApproximableFamily Λ M) := ⟨fun S => (exists_isLUB3 S).choose⟩
instance : CompleteLattice (ApproximableFamily Λ M) := completeLatticeOfSup _ fun S => (exists_isLUB3 S).choose_spec
theorem val_sup_add_val_inf (x y : ApproximableFamily Λ M) : growthRate (x ⊔ y) + growthRate (x ⊓ y) = growthRate x + growthRate y :=
  SupremumConstruction.val_sup_add_val_inf isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem val_strictMono2 : StrictMono (growthRate : ApproximableFamily Λ M → ℝ) := SupremumConstruction.val_strictMono2
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem exists_ub_tendsto_val_of_monotone (a : ℕ → ApproximableFamily Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => growthRate (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => growthRate (a n)) atTop (𝓝 (growthRate b)) := SupremumConstruction.exists_ub_tendsto_val_of_monotone a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem exists_lb_tendsto_val_of_antitone (a : ℕ → ApproximableFamily Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => growthRate (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => growthRate (a n)) atTop (𝓝 (growthRate b)) := SupremumConstruction.exists_lb_tendsto_val_of_antitone a h
private theorem bot_apply_aux (s : OnePoint K) : (⊥ : ApproximableFamily Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (ApproximableFamily Λ M) _ _ ⟨fun _ => ⊥, SupremumConstruction.isCompatible_const ⊥⟩ s) bot_le
theorem val_bot3 : growthRate (⊥ : ApproximableFamily Λ M) = 0 :=
  (congrArg FiniteRankModel.size2 (bot_apply_aux _)).trans (CompleteValuedLattice.val_bot (L := M.Sub Unit))
instance : CompleteValuedLattice (ApproximableFamily Λ M) where
  val := growthRate
  val_sup_add_val_inf2 := val_sup_add_val_inf
  strict := val_strictMono2
  up := exists_ub_tendsto_val_of_monotone
  down := exists_lb_tendsto_val_of_antitone
  val_bot := val_bot3

theorem val_apply2 (s : OnePoint K) (x : ApproximableFamily Λ M) : val (x.1 s) = val x := SupremumConstruction.val_apply2 x s
theorem top_apply2 (s : OnePoint K) : (⊤ : ApproximableFamily Λ M).1 s = ⊤ :=
  le_antisymm le_top (@le_top (ApproximableFamily Λ M) _ _ ⟨fun _ => ⊤, SupremumConstruction.isCompatible_const ⊤⟩ s)
theorem bot_apply2 (s : OnePoint K) : (⊥ : ApproximableFamily Λ M).1 s = ⊥ := bot_apply_aux s
theorem lattice_unitDim_eq : mass2 (ApproximableFamily Λ M) = M.mass2 := congrArg FiniteRankModel.size2 (top_apply2 OnePoint.infty)
def ev (s : OnePoint K) : ApproximableFamily Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_val_inf_apply (x y : ApproximableFamily Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  SupremumConstruction.tendsto_val_of_dist_tendsto_zero2 (SupremumConstruction.tendsto_dist_inf_of_isGLB isGLB_pair)
theorem dist_le_iff_forall (x y : ApproximableFamily Λ M) (ε : ℝ) : ValuedLattice.dist2 x y ≤ ε ↔ ∀ s, ValuedLattice.dist2 (x.1 s) (y.1 s) ≤ ε :=
  by
  have e s : ValuedLattice.dist2 (x.1 s) (y.1 s) = val x + val y - 2 * val (x.1 s ⊓ y.1 s) := by
    rw [ValuedLattice.dist_eq_val_sub_two_inf, val_apply2, val_apply2]
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  simp only [ValuedLattice.dist_eq_val_sub_two_inf x, e]
  refine ⟨fun h s => ?_, fun h => le_of_tendsto (((tendsto_val_inf_apply x y).const_mul 2).const_sub _) (.of_forall h)⟩
  have := ValuedLattice.val_mono3 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))
  rw [val_apply2] at this
  linarith
theorem val_gen (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : val (gen Λ f 𝔟 h) = 𝔟.growthRate :=
  SupremumConstruction.val_at_eq_growthRate (Λ := Λ) 𝔟 f OnePoint.infty
theorem gen_inf (f : ℕ) {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    gen Λ f (𝔟.inf2 otherFamily4) (h.inf2 h') = gen Λ f 𝔟 h ⊓ gen Λ f otherFamily4 h' :=
  (SupremumConstruction.isGLB_of_tendsto_dist_inf (x := gen Λ f 𝔟 h) (y := gen Λ f otherFamily4 h') (m := gen Λ f _ (h.inf2 h'))
    (SupremumConstruction.tendsto_dist_inf_at h h' f)).unique isGLB_pair
theorem gen_sup (f : ℕ) {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    gen Λ f (𝔟.join2 otherFamily4) (h.join2 h') = gen Λ f 𝔟 h ⊔ gen Λ f otherFamily4 h' :=
  (SupremumConstruction.isLUB_of_tendsto_dist_sup (x := gen Λ f 𝔟 h) (y := gen Λ f otherFamily4 h') (j := gen Λ f _ (h.join2 h'))
    (SupremumConstruction.tendsto_dist_join_at h h' f)).unique isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_succ_pull (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_degree_eq Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (SupremumConstruction.pull_at_succ 𝔟 f)
set_option linter.unusedSectionVars false in
theorem isCompatible_const (S : M.Sub Unit) : UniformlyApproximable Λ fun _ => S := SupremumConstruction.isCompatible_const S
def constantLift (Λ : FrobeniusData K) (S : M.Sub Unit) : ApproximableFamily Λ M := ⟨_, isCompatible_const S⟩
theorem const_inf (S T : M.Sub Unit) : constantLift Λ (S ⊓ T) = constantLift Λ S ⊓ constantLift Λ T :=
  (SupremumConstruction.isGLB_of_tendsto_dist_inf (x := constantLift Λ S) (y := constantLift Λ T) (m := constantLift Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ => (ValuedLattice.valDist_self _).symm)).unique isGLB_pair
theorem const_sup (S T : M.Sub Unit) : constantLift Λ (S ⊔ T) = constantLift Λ S ⊔ constantLift Λ T :=
  (SupremumConstruction.isLUB_of_tendsto_dist_sup (x := constantLift Λ S) (y := constantLift Λ T) (j := constantLift Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ => (ValuedLattice.valDist_self _).symm)).unique isLUB_pair
theorem const_top : constantLift Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ => le_top
theorem const_bot : constantLift Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ => bot_le) bot_le
def constHom (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) : BoundedLatticeHom (M.Sub Unit) (ApproximableFamily Λ M) where
  toFun := constantLift Λ
  map_sup' := const_sup
  map_inf' := const_inf
  map_top' := const_top
  map_bot' := const_bot

theorem le_of_tendsto_rel_zero {x y : ApproximableFamily Λ M} (h : Tendsto (fun s => ValuedLattice.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := SupremumConstruction.le_of_tendsto_rel_zero h fun _ => le_rfl
theorem exists_limit_of_approx {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ApproximableFamily Λ M, ∀ᶠ s in cofinite, ValuedLattice.dist2 (c.1 s) (g s) ≤ ε) :
    ∃ c : ApproximableFamily Λ M, Tendsto (fun s => ValuedLattice.dist2 (c.1 s) (g s)) cofinite (𝓝 0) :=
  SupremumConstruction.exists_limit_of_approx h
theorem exists_gen_approx_pair (x y : ApproximableFamily Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ValuedLattice.dist2 x (gen Λ f 𝔞 ha) ≤ ε ∧ ValuedLattice.dist2 y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := SupremumConstruction.exists_common_controlledApprox x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (dist_le_iff_forall _ _ _).2 ha.2, (dist_le_iff_forall _ _ _).2 hb.2⟩

end ApproximableFamily
end LocalModels
end AuxiliaryTheory
