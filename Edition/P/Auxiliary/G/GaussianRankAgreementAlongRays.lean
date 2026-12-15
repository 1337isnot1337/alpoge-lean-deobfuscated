/- Reading edition
Transfers Gaussian rank formulas to tagged paths agreeing with linear rays, including
relative sizes of coordinate cuts, their intersections, and controlled approximations.
-/

module

public import P.Auxiliary.G.GaussianCoordinateSubmoduleFormulas
public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds
import P.Auxiliary.P.PreorderedMatrixFunctionalWitness
import P.Auxiliary.M.MeasuredRealizationIdentities
import P.Auxiliary.C.CoordinateTailFiltration

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianRankPaths

variable {C R J : Type}

def taggedPathMap (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tagged_path_map_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : taggedPathMap p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_unit_eq [Preorder C] [Preorder R] {r : OrderedMatrixRank C R} (ρ : RankRealization r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [RankRealization.low]

theorem cut_out_in_weight_pull_path {r : TaggedMatrixRank C R} (ρ : RankRealization r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (taggedPathMap pc) (taggedPathMap pr)).cut2 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.cut2 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have models_exist_in_every_dimension : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have hRhoRelation := ρ.isGLB_ray_cut ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [models_exist_in_every_dimension] at hRhoRelation
  exact (RankRealization.isGLB_ray_cut _ _ _ _ _).unique hRhoRelation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linearRay (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure GaussianRayAgreement (r : TaggedMatrixRank C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : TaggedMatrixRank E E) (ξ : J → E) :
    Prop where
  hInitialCondition3 : IsGaussianRank r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (taggedPathMap pr ∘ b) (taggedPathMap pc ∘ a) m =
      r'.N (taggedPathMap (linearRay ξ) ∘ b) (taggedPathMap (linearRay ξ) ∘ a) m

variable {r : TaggedMatrixRank C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : TaggedMatrixRank E E} {ξ : J → E}

def MutuallyComparable (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : RankRealization r) (ρ' : RankRealization r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  RankRealization.CorrespondingSubmodules (ρ.pull (taggedPathMap pc) (taggedPathMap pr)) (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace GaussianRayAgreement
variable (h : GaussianRayAgreement r pc pr c₀ r₀ r' ξ)
include h

theorem one_eq_exp (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.one2 ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.hInitialCondition3.one_eq_exp _ _ c d)

theorem pairEval_col (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (taggedPathMap _), tagged_path_map_apply, linearRay, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.hInitialCondition3.pairEval_col _ β β')

theorem pairEval_row (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (taggedPathMap _), tagged_path_map_apply, linearRay, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.hInitialCondition3.pairEval_row _ β β')

variable (j₀ : J) (ρ : RankRealization r) (ρ' : RankRealization r')

theorem rel_eq_of_mem_graphClosure {j₀ : J} {ρ : RankRealization r} {ρ' : RankRealization r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : MutuallyComparable pc pr ξ j₀ ρ ρ' A A') (hB : MutuallyComparable pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem corresponding_high_inf_low_sup_base {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.high (taggedPathMap pc ∘ a) ⊓ ρ.low (taggedPathMap pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (taggedPathMap (linearRay ξ) ∘ a) ⊓ ρ'.low (taggedPathMap (linearRay ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := LatticeInterpolation.compare_high_inf_low_sup_base (ρ.pull (taggedPathMap pc) (taggedPathMap pr)) (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_unit_eq, low_unit_eq] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem corresponding_base : MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [RankRealization.high] using h.corresponding_high_inf_low_sup_base j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem corresponding_U_sup_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [RankRealization.high, RankRealization.low, tagged_path_map_apply, linearRay] using
    h.corresponding_high_inf_low_sup_base j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem corresponding_U_inf_K_sup_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [RankRealization.high, RankRealization.low, tagged_path_map_apply, linearRay, h.hc] using
    h.corresponding_high_inf_low_sup_base j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem corresponding_cut_coordinate (j : J) (c b : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ'.coordinateSubmodule (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (taggedPathMap pc) (taggedPathMap pr)).ray_cuts_correspond (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : linearRay ξ j = upperRay 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [cut_out_in_weight_pull_path, cut_out_in_weight_pull_path, h.hr, e, linearRay, zero_smul] at cut

theorem corresponding_finset_sup_base {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, MutuallyComparable pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.corresponding_base j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact RankRealization.CorrespondingSubmodules.sup (hA b) ih

theorem rel_cut_eq (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  rw [h.rel_eq_of_mem_graphClosure (h.corresponding_cut_coordinate j ρ ρ' j c b) (h.corresponding_base j ρ ρ'), h.hInitialCondition3.rel_cut_base_scale, h.hInitialCondition3.coordinate_rel_eq_gaussian_tail,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_cut_inf_eq (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  exact (h.rel_eq_of_mem_graphClosure (RankRealization.CorrespondingSubmodules.inf (h.corresponding_cut_coordinate j ρ ρ' j 0 a) (h.corresponding_cut_coordinate j ρ ρ' j' 0 b)) (h.corresponding_base j ρ ρ')).trans
    (h.hInitialCondition3.inf_rel_eq_gaussian_quadrant ρ' _ _ hp hq hs a b)

theorem exists_finite_cut_cover (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  obtain ⟨B, hB⟩ := h.hInitialCondition3.exists_finite_cut_sup_approx ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_mono_left (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.rel_eq_of_mem_graphClosure (h.corresponding_U_sup_base j ρ ρ' j hy.le c) (h.corresponding_finset_sup_base j ρ ρ' _ fun b => h.corresponding_cut_coordinate j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (CoordinateFiltrations.rel_sup_le_add2 _ _ _).trans ?_
  rw [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← CoordinateFiltrations.coordinate_pos_smul ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem controlled_approx_cut_of_lt (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.ControlledApprox atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  have hRhoAux := MeasuredSystem.ControlledApprox.sup_left (h.hInitialCondition3.tendsto_rel_higher_slope_cut ρ' (ξ j) c hb)
    (.of_le2 (.of_forall fun _ => CoordinateFiltrations.base_le_coordinate ρ' (ξ j) b ⟨0, c⟩))
  refine hRhoAux.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.rel_eq_of_mem_graphClosure (h.corresponding_U_inf_K_sup_base j ρ ρ' j hy c _) (h.corresponding_cut_coordinate j ρ ρ' j c b)).symm

end GaussianRayAgreement
end AuxiliaryTheory.PlanarValuation.GaussianRankPaths
