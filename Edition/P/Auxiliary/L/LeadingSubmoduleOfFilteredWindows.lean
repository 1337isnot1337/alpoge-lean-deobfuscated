/- Reading edition
Defines the leading submodule obtained by summing graded projections of a filtered window,
computes its dimension, and shows it stabilises as the window grows, yielding the growth
rate.
-/

module
public import P.Auxiliary.S.ShiftedUnitWindowDimension

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def sumRow (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem arithmetic_action_sum_row {n : ℕ} (x : Fin n → M.W) : act2 M.W (sumRow K n) x () = ∑ i, x i := by
  simp [arithmeticAction_apply, sumRow]

variable (c : CellDecomposition M) (n : ℕ) (N : ℤ)

def diagonal2 : M.Sub (Fin n) := joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N).map (sumRow K n)

def sumGradedProjections (x : Fin n → M.W) : M.W := ∑ i : Fin n, prob c (N - i) (x i)

variable {c n N}

theorem proj_sum_graded_projections (x : Fin n → M.W) (i : Fin n) : prob c (N - i) (sumGradedProjections c n N x) =
    prob c (N - i) (x i) := by
  rw [sumGradedProjections, map_sum, Finset.sum_eq_single i
    (fun j _ hj => projection_orthogonal c (fun h => hj (Fin.ext (by omega))) _) (by simp), projection_idempotent]

theorem lead_mono {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  SubmoduleModel.Sub.map_mono2 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_join_shifted_unit_iff {x : Fin n → M.W} :
    x ∈ (joinShiftedUnit (intStep c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (intStep c.z (N - i + 1)).toSubmodule2 := by
  rw [mem_coefficient_window_iff]; simp only [add_sub_right_comm]

private theorem base_change_point_eq_zero_of_mem {x : Fin n → M.W} (hx : x ∈ (joinShiftedUnit (intStep c.z) n (N + 1)).1) (i : Fin n) :
    prob c (N - i) (x i) = 0 :=
  mem_intStep_iff_projections_below.1 (mem_join_shifted_unit_iff.1 hx i) _ (lt_add_one _)

private theorem proj_eq_of_mem_graded_block {d : Fin n → M.W} (hd : d ∈ (diagonal2 c n N).1) (i : Fin n) :
    prob c (N - i) (d i) = d i := by
  have h : d i ∈ (intStep c.z (N - i) ⊓ intStep c.z' (-(N - i))).toSubmodule2 := mem_coefficient_window_iff.1 hd i
  exact projection_eq_self_of_mem_both (SubmoduleModel.Sub.mem_inf_toSubmodule.1 h).1 (SubmoduleModel.Sub.mem_inf_toSubmodule.1 h).2

private theorem projections_mem_graded_block (x : Fin n → M.W) : (fun i : Fin n => prob c (N - i) (x i)) ∈ (diagonal2 c n N).1 := by
  unfold diagonal2
  exact mem_coefficient_window_iff.2 fun i => SubmoduleModel.Sub.mem_inf_toSubmodule.2 ⟨projection_mem_intStep c _ _, projection_mem_opposite_intStep c _ _⟩

private theorem sum_graded_projections_of_diagonal {d : Fin n → M.W} (hd : d ∈ (diagonal2 c n N).1) :
    sumGradedProjections c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => proj_eq_of_mem_graded_block hd i

private theorem sub_projections_mem_next_shift {x : Fin n → M.W} (hx : x ∈ (joinShiftedUnit (intStep c.z) n N).1) :
    x - (fun i : Fin n => prob c (N - i) (x i)) ∈ (joinShiftedUnit (intStep c.z) n (N + 1)).1 :=
  mem_join_shifted_unit_iff.2 fun i => sub_projection_mem_next_step (mem_coefficient_window_iff.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ joinShiftedUnit (intStep c.z) n N)
include hS

theorem mem_lead_iff {w : M.W} : w ∈ (lead c n N S).toSubmodule2 ↔ ∃ x ∈ S.1, sumGradedProjections c n N x = w := by
  rw [lead, SubmoduleModel.Sub.mem_map_toSubmodule]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := SubmoduleModel.Sub.mem_inf2.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := SubmoduleModel.Sub.mem_sup2.1 hy
    refine ⟨s, hs, ?_⟩
    rw [arithmetic_action_sum_row, ← sum_graded_projections_of_diagonal hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, base_change_point_eq_zero_of_mem hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => prob c (N - i) (x i), SubmoduleModel.Sub.mem_inf2.2 ⟨SubmoduleModel.Sub.mem_sup2.2
      ⟨x, hx, _, neg_mem (sub_projections_mem_next_shift (hS hx)), by abel⟩, projections_mem_graded_block x⟩, ?_⟩
    rw [arithmetic_action_sum_row]
    rfl

theorem dimension_lead : FiniteRankModel.size2 (lead c n N S) =
    FiniteRankModel.size2 S - FiniteRankModel.size2 (M := M) (S ⊓ joinShiftedUnit (intStep c.z) n (N + 1)) := by
  have hInfEqBot : (S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N ⊓ SubmoduleModel.Sub.comap2 (sumRow K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (SubmoduleModel.Sub.le_iff_mem.2 fun y hy => SubmoduleModel.Sub.mem_bot2.2 ?_)
    obtain ⟨hT, h0⟩ := SubmoduleModel.Sub.mem_inf2.1 hy
    have hd := (SubmoduleModel.Sub.mem_inf2.1 hT).2
    have hs : ∑ j, y j = 0 := (arithmetic_action_sum_row (K := K) y).symm.trans (congrFun (SubmoduleModel.Sub.mem_bot2.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← proj_eq_of_mem_graded_block hd i, ← proj_sum_graded_projections, sum_graded_projections_of_diagonal hd, hs, map_zero]
  have hinf : (S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N ⊓ joinShiftedUnit (intStep c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (SubmoduleModel.Sub.le_iff_mem.2 fun y hy => SubmoduleModel.Sub.mem_bot2.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := SubmoduleModel.Sub.mem_inf2.1 hy
    rw [← proj_eq_of_mem_graded_block (SubmoduleModel.Sub.mem_inf2.1 hT).2 i]
    exact base_change_point_eq_zero_of_mem hy i
  have hsup : (S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N ⊔ joinShiftedUnit (intStep c.z) n (N + 1) =
      S ⊔ joinShiftedUnit (intStep c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine SubmoduleModel.Sub.le_iff_mem.2 fun x hx => SubmoduleModel.Sub.mem_sup2.2 ⟨fun i => prob c (N - i) (x i),
      SubmoduleModel.Sub.mem_inf2.2 ⟨SubmoduleModel.Sub.mem_sup2.2 ⟨x, hx, _, neg_mem (sub_projections_mem_next_shift (hS hx)), by abel⟩,
        projections_mem_graded_block x⟩, _, sub_projections_mem_next_shift (hS hx), by abel⟩
  have h1 := FiniteRankModel.dim_eq_map_add_ker (sumRow K n) ((S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N)
  have h2 := FiniteRankModel.dim_sup_add_dim_inf ((S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N) (joinShiftedUnit (intStep c.z) n (N + 1))
  have h3 := FiniteRankModel.dim_sup_add_dim_inf S (joinShiftedUnit (intStep c.z) n (N + 1))
  rw [hInfEqBot, FiniteRankModel.dim_bot] at h1
  rw [hsup, hinf, FiniteRankModel.dim_bot] at h2
  rw [lead]
  linarith
omit hS

private theorem lead_eq_of_same_sums {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ joinShiftedUnit (intStep c.z) n N) (hA' : A' ≤ joinShiftedUnit (intStep c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, sumGradedProjections c n N x = w) ↔ ∃ x ∈ A'.1, sumGradedProjections c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (SubmoduleModel.Sub.le_of_toSubmodule_le fun w hw => (mem_lead_iff hA').2 ((h w).1 ((mem_lead_iff hA).1 hw)))
    (SubmoduleModel.Sub.le_of_toSubmodule_le fun w hw => (mem_lead_iff hA).2 ((h w).2 ((mem_lead_iff hA').1 hw)))

private theorem sum_graded_projections_cons_zero (x : Fin n → M.W) :
    sumGradedProjections c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = sumGradedProjections c n N x := by
  rw [sumGradedProjections, sumGradedProjections, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem sum_graded_projections_trunc (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    sumGradedProjections c n N (act2 M.W (trunc K n (n + 1)) y) = sumGradedProjections c (n + 1) N y := by
  rw [trunc_action_eq_restrict (Nat.le_succ n), sumGradedProjections, sumGradedProjections, Fin.sum_univ_castSucc, Fin.val_last,
      projection_zero_below_bound h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M)

def gradedMatrixAction (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (filteredWindow 𝔟 (intStep c.z) g (2 * c.R + 1) c.R)

private theorem filtered_window_inf_shift :
    filteredWindow 𝔟 (intStep c.z) g n N ⊓ joinShiftedUnit (intStep c.z) n (N + 1) = filteredWindow 𝔟 (intStep c.z) g n (N + 1) := by
  rw [filteredWindow, filteredWindow, inf_assoc, inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem dimension_stable_lead (c : CellDecomposition M) : FiniteRankModel.size2 (gradedMatrixAction 𝔟 g c) = 𝔟.growthRate := by
  rw [gradedMatrixAction, dimension_lead (filtered_window_le_window 𝔟 (intStep c.z)), filtered_window_inf_shift]
  exact dim_filtered_window_difference 𝔟 (intStep c.z) hg (intStep_eq_bot_of_lt c.int (by omega)) (intStep_eq_top_of_le_neg c.int (by omega))

private theorem lead_extend_upper (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (filteredWindow 𝔟 (intStep c.z) g (n + 1) (N + 1)) =
        lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) := by
  refine lead_eq_of_same_sums (filtered_window_le_window 𝔟 _) (filtered_window_le_window 𝔟 _) fun w => ?_
  rw [filtered_window_eq_map_mul_X 𝔟 (intStep c.z) hg (intStep_eq_bot_of_lt c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [mul_X_action_eq_cons_zero, sum_graded_projections_cons_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [mul_X_action_eq_cons_zero, sum_graded_projections_cons_zero]⟩

private theorem lead_succ_eq_of_lt_neg_radius (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (filteredWindow 𝔟 (intStep c.z) g (n + 1) N) = lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) := by
  refine lead_eq_of_same_sums (filtered_window_le_window 𝔟 _) (filtered_window_le_window 𝔟 _) fun w => ?_
  rw [← map_trunc_filtered_window 𝔟 (intStep c.z) hg (intStep_eq_top_of_le_neg c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, sum_graded_projections_trunc h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (sum_graded_projections_trunc h y).symm⟩

theorem lead_eq_stable_lead (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) =
    gradedMatrixAction 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [lead_extend_upper 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [lead_succ_eq_of_lt_neg_radius 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end LocalModels.GradedJet
end AuxiliaryTheory
