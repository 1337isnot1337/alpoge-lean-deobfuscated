/- Reading edition
Defines the dimension of jets intersected with a tensor of subspaces and proves recursions
when the sequence is eventually full or initially trivial, adding the growth rate per
step.
-/

module
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

theorem trunc_action_eq_restrict (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    act2 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticAction_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem mul_X_action_eq_cons_zero (q : ℕ) (x : Fin q → M.W) :
    act2 M.W (multMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [arithmeticAction_apply, multMatrix, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def jetIntersectionDim (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteRankModel.size2 (M := M) (𝔟.jets g q ⊓ productSub fun i : Fin q => X i)

theorem jet_intersection_dim_zero (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionDim g 0 X = 0 := by
  rw [jetIntersectionDim, SubmoduleModel.Sub.eq_of_isEmpty (_ ⊓ _) ⊤, FiniteRankModel.dim_top]
  simp

theorem jet_intersection_dim_succ_of_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.jetIntersectionDim g (q + 1) X = 𝔟.jetIntersectionDim g q X + 𝔟.growthRate := by
  have hD : (productSub fun i : Fin (q + 1) => X i) =
      (productSub fun i : Fin q => X i).comap2 (trunc K q (q + 1)) := by
    refine SubmoduleModel.Sub.ext2 fun x => ?_
    rw [SubmoduleModel.Sub.mem_comap2, mem_sigmaTensor_iff, mem_sigmaTensor_iff, Fin.forall_fin_succ']
    simp [trunc_action_eq_restrict, h]
    rfl
  have hTruncDimension := FiniteRankModel.dim_eq_map_add_ker (trunc K q (q + 1)) (𝔟.jets g (q + 1))
  rw [𝔟.map_trunc_jets hg q.le_succ, 𝔟.val_jet hg, 𝔟.val_jet hg] at hTruncDimension
  unfold jetIntersectionDim
  rw [hD, FiniteRankModel.dim_eq_map_add_ker (trunc K q (q + 1)) (𝔟.jets g (q + 1) ⊓ _), SubmoduleModel.Sub.map_inf_comap,
    𝔟.map_trunc_jets hg q.le_succ, inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq]
  push_cast at hTruncDimension
  linarith

theorem jet_intersection_dim_succ_of_bot (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.jetIntersectionDim g (q + 1) X = 𝔟.jetIntersectionDim g q fun i => X (i + 1) := by
  have hinj : SubmoduleModel.Sub.comap2 (multMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => SubmoduleModel.Sub.mem_bot2.2 <| funext fun i => by
      simpa only [mul_X_action_eq_cons_zero, Fin.cons_succ, Pi.zero_apply] using congrFun (SubmoduleModel.Sub.mem_bot2.1 hx) i.succ
  have hD : (productSub fun i : Fin q => X (i + 1)) =
      (productSub fun i : Fin (q + 1) => X i).comap2 (multMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine SubmoduleModel.Sub.ext2 fun x => ?_
    rw [SubmoduleModel.Sub.mem_comap2, mem_sigmaTensor_iff, mem_sigmaTensor_iff, mul_X_action_eq_cons_zero, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (productSub fun i : Fin (q + 1) => X i) ≤
      SubmoduleModel.Sub.map (multMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, SubmoduleModel.Sub.mem_bot2] using (mem_sigmaTensor_iff _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, SubmoduleModel.Sub.mem_top2 _, by rw [mul_X_action_eq_cons_zero, ← h0, Fin.cons_self_tail]⟩
  unfold jetIntersectionDim
  rw [hD, ← 𝔟.comap_X_pow_jets hg q 1, ← SubmoduleModel.Sub.comap_inf2, ← FiniteRankModel.dim_map_of_comap_bot hinj,
    SubmoduleModel.Sub.map_comap_eq2, inf_eq_right.2 (inf_le_right.trans hle)]

theorem jet_intersection_dim_add_of_top_tail (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.jetIntersectionDim g (q + n) X = 𝔟.jetIntersectionDim g q X + n * 𝔟.growthRate := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.jet_intersection_dim_succ_of_top hg (h _ (by omega)), ih]
    push_cast
    ring

theorem jet_intersection_dim_add_of_bot_prefix (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.jetIntersectionDim g (q + n) X = 𝔟.jetIntersectionDim g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.jet_intersection_dim_succ_of_bot hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem jet_intersection_dim_one (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.jetIntersectionDim g 1 X = FiniteRankModel.size2 (M := M) (𝔟.eval2 (kernelVector g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : act2 M.W (coord2 K 1 0) x = fun _ => x 0 := by
    funext u
    simp [arithmeticAction_apply, coord2]
  have hinj : SubmoduleModel.Sub.comap2 (coord2 K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    SubmoduleModel.Sub.mem_bot2.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (SubmoduleModel.Sub.mem_bot2.1 hx) ())
  have hD : (productSub fun i : Fin 1 => X i) = (X 0).comap2 (coord2 K 1 0) :=
    SubmoduleModel.Sub.ext2 fun x => by simp [mem_sigmaTensor_iff, hact, Fin.forall_fin_one]
  unfold jetIntersectionDim
  rw [← FiniteRankModel.dim_map_of_comap_bot hinj, hD, SubmoduleModel.Sub.map_inf_comap, 𝔟.map_first_coord_jet_eq_eval hg]

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
