/- Reading edition
The terminal space vanishes in degree zero. In degree n+1 its dimension is at most the degree
n plane dimension. Over infinite fields, use line slices to bound the plane dimension.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarChartsAndJetSteps

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectiveStarData
open LocalModels LocalModels.ProjectiveStarData SubmoduleModel.Sub FiniteRankModel GradedReduction MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}

theorem plane_space_le_stage_zero : P.E n ≤ tightenedE P n 0 := fun _ hx =>
  ⟨hx, (mem_productSub_iff _ _).2 fun m => by simpa using ((mem_E_iff P).1 hx).1 m⟩

theorem terminal_stage_zero_face {x : TernaryMultiIndex n → M.W} (hx : x ∈ (tightenedE P n (n + 1)).1) {m :
    TernaryMultiIndex n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (mem_productSub_iff _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (mem_bot2.1 this) ()

theorem degree_zero_terminal_eq_bot : tightenedE P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => mem_bot2.2 <| funext fun m =>
  terminal_stage_zero_face P hx (by have := sum_permuted_exponents 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem restrict_up_zero_mem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : TernaryMultiIndex (n + 1) → M.W} (hx : x ∈ (transformedStepSubmodule g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (transformedStepSubmodule g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := symPow_action_up_of_single_row hinv h₀
  rw [inverse_polynomial_action_cancel hg] at e
  refine ⟨y ∘ up 1, (mem_productSub_iff _ _).2 fun m => ?_, ?_⟩
  · simpa [up_apply] using (mem_productSub_iff _ _).1 hy (up 1 m)
  · rw [e, matrixAction_comp_apply, ← homogeneous_substitution_matrix_mul, Matrix.nonsing_inv_mul g hg.isUnit,
      homogeneous_substitution_matrix_one, matrixAction_one_apply]

theorem terminal_dim_le_prev_plane_dim : relativeDimension (tightenedE P (n + 1) (n + 2)) ≤ relativeDimension (P.E n) := by
  have ker : tightenedE P (n + 1) (n + 2) ⊓ comap2 (selectionMatrix K (up 0)) (⊥ : M.Sub (TernaryMultiIndex n)) = ⊥ :=
    le_bot_iff.1 fun x hx => mem_bot2.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact terminal_stage_zero_face P hx.1 hm
      · obtain ⟨m', rfl⟩ := exists_up_of_ne_zero hm
        exact congrFun (mem_bot2.1 (mem_comap_reindex.1 hx.2)) m'
  rw [dim_eq_map_add_ker (selectionMatrix K (up 0 : TernaryMultiIndex n → _)), ker, dim_bot, add_zero]
  refine dim_mono fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_reindex.1 hy
  refine (mem_E_iff P).2 ⟨fun m => ?_, fun j a => restrict_up_zero_mem (planeChart_det_ne_zero j a) (planeChart_row_one j a)
    (((mem_E_iff P).1 hx.1).2 j a) fun _ => terminal_stage_zero_face P hx⟩
  have hm : m.1 0 < n + 1 := by have := sum_permuted_exponents 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [up_apply, hm, ← sub_sub] using (mem_productSub_iff _ _).1 hx.2 (up 0 m)

def reflectSecondCoord {k : ℕ} (D : Data2 M k) : Data2 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  pairwise_first_rows_independent v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.pairwise_first_rows_independent h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def reflectedLineData : Data2 M (primeFieldProjectivePoints p K).card := reflectSecondCoord (chartSupportData
    (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R))

theorem line_family_fiber_eq_infty : (reflectedLineData P).supportFiltration.eval2 (1, 0) =
    truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) *
    P.c.R) OnePoint.infty := by
  simpa [truncatedSupportFiber, point2] using support_genericFiber_changeCoordinates _ (reflectedLineData P) !![1,
      0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem line_family_total_radius : (reflectedLineData P).totalRadius = (p + 1) * ((p + 1) * P.c.R) :=
    totalRadius_projective_line (extendProjectiveFamily p P.H) ((p + 1) * P.c.R)

theorem line_family_chart_and_value (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ j, ∃ c : K, directionMatrix K j 0 = c • (reflectedLineData P).g v 0 ∧ (reflectedLineData P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := exists_chart_and_value (integerStep_H P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [reflectedLineData, reflectSecondCoord]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [directionMatrix, chartMatrix, embed2, Algebra.algebraMap_eq_smul_one]

theorem projected_slice_mem_slotFamily {i : ℕ} (hi : i ≤ n) {x : TernaryMultiIndex n → M.W} (hx : x ∈ (tightenedE P n i).1) {π}
    (hπ : IsCellProjection P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (slotFamily (reflectedLineData P) (oppositeCell P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine mem_slotFamily_of_mem_transformed _ ((mem_productSub_iff _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := line_family_chart_and_value P v
  obtain ⟨y, -, rfl⟩ := ((mem_E_iff P).1 hx.1).2 j 0
  refine transformedFamily_le_of_row_smul ((reflectedLineData P).det v) hg
    (fun r r' h => Filtration2.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (mem_productSub_iff _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := slice_zero (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (slice_two (Equiv.swap 1 2) _ r).trans (by omega)
    have := planeChart_projected_coeff_mem_H P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [SubmoduleModel.matrix_action_map_end]
    exact funext fun r => congrArg π (congrFun ((planeChart_zero_block_form j).symPow_action_slice (Nat.sub_le n i) y).symm r)

theorem stage_dim_le_next_add_slot_dim {i : ℕ} (hi : i ≤ n) : relativeDimension (tightenedE P n i) ≤ relativeDimension (tightenedE P n (i + 1)) +
    relativeDimension (slotFamily (reflectedLineData P) (oppositeCell P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_projection P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (slice_two (finRotate 3) _ r).trans (by omega)
  refine (dim_le_of_map_le_sup (selectionMatrix K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := slotFamily (reflectedLineData P) (oppositeCell P.c (P.c.R - i)) i (n - i + 1))
    (Z := productSub fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (dim_mono fun x hx => ⟨hx.1.1, (mem_productSub_iff _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := mem_map_reindex.1 hy
    refine mem_sup2.2 ⟨_, projected_slice_mem_slotFamily P hi hx hπ, fun r => _ - π _, (mem_productSub_iff _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (mem_productSub_iff _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := exists_slice_of_third_eq (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (mem_productSub_iff _ _).1 (mem_comap_reindex.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (mem_productSub_iff _ _).1 hx.1.2 m

theorem supportFiltration_eval_boundedBy :
    IsIntegerStep (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H)
        ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← line_family_fiber_eq_infty, ← line_family_total_radius]
  exact (reflectedLineData P).supportFiltration_eval_boundedBy (by simp)

theorem line_fiber_inf_le_plane_step (i r : ℕ) :
    oppositeCell P.c (P.c.R - i) ⊓ ((reflectedLineData P).supportFiltration.eval2 (1, 0)).step ((reflectedLineData P).totalRadius -
        ((primeFieldProjectivePoints p K).card * i + r : ℕ)) ≤
      P.jetFiberPlusScaledDual.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [line_family_total_radius, line_family_fiber_eq_infty, card_embedded_projective_line]
  refine le_trans (inf_le_inf_left _ (Filtration2.anti _ (le_of_eq ?_))) ((oppositeCell_inf_step_le_box_step P.c
      (supportFiltration_eval_boundedBy P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (Filtration2.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem plane_dim_le_terminal_add_sum (n : ℕ) : relativeDimension (P.E n) ≤ relativeDimension (tightenedE P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), relativeDimension (P.jetFiberPlusScaledDual.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    oppositeCell P.c (P.c.R - i) ⊓ ((reflectedLineData P).supportFiltration.eval2 (1, 0)).step ((reflectedLineData P).totalRadius -
        ((primeFieldProjectivePoints p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, relativeDimension (P.E n) ≤ relativeDimension (tightenedE P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), relativeDimension (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using dim_mono (plane_space_le_stage_zero P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), stage_dim_le_next_add_slot_dim P (n := n) (i := N) (by omega),
        dim_slotFamily_le_sum_eval (reflectedLineData P) (oppositeCell P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => relativeDimension (Y i r)]
  refine Finset.sum_le_sum fun d _ => sum_dim_cell_subspaces_le P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using line_fiber_inf_le_plane_step P i (d - i)

end ProjectiveStarData
end AuxiliaryTheory.PrimeCoordinates
