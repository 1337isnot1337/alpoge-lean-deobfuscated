/- Reading edition
Builds joined shifted unit subspaces and filtered windows intersecting them with jet
spaces, proves monotonicity and map identities, and shows the dimension increments by the
growth rate when one window end is full.
-/

module
public import P.Auxiliary.I.IntegerStepProjectorDecomposition

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def joinShiftedUnit (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := productSub fun i : Fin n => s (N - i)

theorem mem_coefficient_window_iff {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (joinShiftedUnit s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).toSubmodule2 := mem_sigmaTensor_iff _ x

theorem coefficient_window_mono {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    joinShiftedUnit s n N ≤ joinShiftedUnit s' n N' := sigmaTensor_mono fun i => h i

theorem coefficient_window_succ_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : joinShiftedUnit s n (N + 1) ≤ joinShiftedUnit s n N :=
  coefficient_window_mono fun _ => hs (by omega)

theorem support_eq_coefficient_window (z : M.F) (R : ℕ) : jetStepSpace z R = joinShiftedUnit (intStep z) (2 * R) R := by
  simp [jetStepSpace, joinShiftedUnit, intStep]

theorem mul_X_action_eq_cons_zero {n : ℕ} (x : Fin n → M.W) :
    act2 M.W (multMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [arithmeticAction_apply, multMatrix, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem trunc_action_eq_restrict {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    act2 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [arithmeticAction_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem coordinate_action_eq_apply {e : ℕ} (j : Fin e) (x : Fin e → M.W) : act2 M.W (coord2 K e j) x () = x j := by
  simp [arithmeticAction_apply, coord2, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def filteredWindow (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.jets g n ⊓ joinShiftedUnit s n N

theorem filtered_window_le_window : filteredWindow 𝔟 s g n N ≤ joinShiftedUnit s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_zero_mem_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.jets g (n + 1)).1 ↔ x ∈ (𝔟.jets g n).1 := by
  rw [← 𝔟.comap_X_pow_jets hg n 1, mem_comap2, mul_X_action_eq_cons_zero]

theorem filtered_window_eq_map_mul_X (h : s (N + 1) = ⊥) :
    filteredWindow 𝔟 s g (n + 1) (N + 1) = (filteredWindow 𝔟 s g n N).map (multMatrix (X ^ 1) n (n + 1)) := by
  refine ext2 fun y => ?_
  simp only [filteredWindow, mem_map2, mem_inf2, mem_coefficient_window_iff, mul_X_action_eq_cons_zero]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (mem_bot2.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(cons_zero_mem_iff 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(cons_zero_mem_iff 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem map_trunc_filtered_window (h : s (N - n) = ⊤) :
    (filteredWindow 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = filteredWindow 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine ext2 fun y => ?_
  rw [mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [filteredWindow, mem_inf2, mem_coefficient_window_iff] at hx ⊢
    rw [← 𝔟.map_trunc_jets hg ht, mem_map2]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [trunc_action_eq_restrict ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [filteredWindow, mem_inf2, mem_coefficient_window_iff, ← 𝔟.map_trunc_jets hg ht, mem_map2] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, mem_inf2.2 ⟨hx, mem_coefficient_window_iff.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [trunc_action_eq_restrict ht] at this

theorem dim_filtered_window_of_bot (h : s (N + 1) = ⊥) : FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) (N + 1)) = FiniteRankModel.size2 (filteredWindow 𝔟 s g n N) :=
  by
  have hk : comap2 (multMatrix (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine ext2 fun x => ?_
    simp only [mem_comap2, mem_bot2, mul_X_action_eq_cons_zero]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [filtered_window_eq_map_mul_X 𝔟 s hg h, FiniteRankModel.dim_eq_map_add_ker (multMatrix (X ^ 1) n (n + 1)) (filteredWindow 𝔟 s g n N), hk, inf_bot_eq,
    FiniteRankModel.dim_bot, add_zero]

theorem dim_filtered_window_of_top (h : s (N - n) = ⊤) : FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) N) = FiniteRankModel.size2 (filteredWindow 𝔟 s g n N) + 𝔟.growthRate :=
  by
  have ht := Nat.le_succ n
  have hw : comap2 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ joinShiftedUnit s (n + 1) N := by
    intro x hx
    rw [mem_comap2, mem_bot2, trunc_action_eq_restrict ht] at hx
    refine mem_coefficient_window_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := FiniteRankModel.dim_eq_map_add_ker (trunc K n (n + 1)) (filteredWindow 𝔟 s g (n + 1) N)
  have hTruncAux := FiniteRankModel.dim_eq_map_add_ker (trunc K n (n + 1)) (𝔟.jets g (n + 1))
  rw [map_trunc_filtered_window 𝔟 s hg h] at e2
  rw [𝔟.map_trunc_jets hg ht, 𝔟.val_jet hg, 𝔟.val_jet hg] at hTruncAux
  simp only [filteredWindow, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at hTruncAux
  linarith

theorem dim_filtered_window_difference (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) N) - FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) (N + 1)) = 𝔟.growthRate := by
  rw [dim_filtered_window_of_bot 𝔟 s hg h₀, dim_filtered_window_of_top 𝔟 s hg h₁]
  ring

end LocalModels.GradedJet
end AuxiliaryTheory
