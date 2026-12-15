/- Reading edition
Proves reduced bases exist for all ranks by induction from rank zero, then bounds every
constant uniformly by one jump of the growth function applied to the dimension bound.
-/

module
public import P.Arithmetic.R.ReducedBasisInductionStep
public import P.Vojta.C.ComputableGrowthJumps

@[expose] public section

noncomputable section

open NumberField Module
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

private theorem reduced_basis_rank_zero {d c : ℕ} (hc : 1 ≤ c) : reducedBasisAtRank 0 d c := by
  intro K _ _ _ E _ _ _ _ _ hE N M _ _
  have hD := one_le_abs_discr2 K
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) ^ c := one_le_pow₀ hD
  have h1 : (1 : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c := by nlinarith
  refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
    ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩, le_rfl, ?_, h1⟩
  simpa using h1

private theorem reduced_basis_of_rank_le {G : ℕ → ℕ} (hG : Good G) {b d : ℕ} (hd : d ≤ b) :
    ∀ m, m ≤ b → reducedBasisAtRank m d (G^[18 * m + 1] b) := by
  intro m
  induction m with
  | zero => intro _; exact reduced_basis_rank_zero (hG.one_le_bound3 (i := 0))
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h' := h.succ_rank hG (hG.of_le2 _ (by omega)) (hG.of_le2 _ hd)
    have he : 18 * (m + 1) + 1 = 18 + (18 * m + 1) := by ring
    rwa [he, Function.iterate_add_apply]

private theorem mul_pow_mono_of_one_le {D : ℝ} (hD : 1 ≤ D) {a c : ℕ} (h : a ≤ c) :
    (a : ℝ) * D ^ a ≤ (c : ℝ) * D ^ c :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hD h) (by positivity) (by positivity)

private theorem iterate_sq_le_jump {G : ℕ → ℕ} (hG : Good G) {b m : ℕ} (hm : m ≤ b) :
    (G^[18 * m + 1] b) ^ 2 + 2 * G^[18 * m + 1] b ≤ jump2 G b := by
  set c₀ := G^[18 * m + 1] b
  have h1 : (c₀ + 1) ^ 2 ≤ G^[0 + 1] c₀ :=
    hG.mul_le_next_iterate2 (by simp) (by simp)
  have h2 : (c₀ + 1) ^ 2 ≤ G^[18 * m + 2] b := by
    have := hG.le_iterate_add_of_nested (j := 1) (i := 18 * m + 1) (b := b) h1
    rwa [show 1 + (18 * m + 1) = 18 * m + 2 by ring] at this
  have hEighteenLe : 18 ≤ G^[2] b := hG.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)
  have hmLeIter : m ≤ G^[2] b := hG.of_le2 2 hm
  have h3 : 18 * m ≤ G^[3] b := hG.val_prod_le_add hEighteenLe hmLeIter
  have h4 : 18 * m + 2 ≤ G^[4] b := hG.val_add_le (hG.up h3 (by omega)) (hG.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num))
  have h5 : G^[18 * m + 2] b ≤ jump2 G b := hG.iterate_le_jump (hG.up h4 (by omega))
  nlinarith
theorem reduced_basis_jump_bound {G : ℕ → ℕ} (hG : Good G) {b : ℕ} {K : Type} [Field K] [NumberField K] {E : Type}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (hd : finrank ℚ K ≤ b) (hm : finrank K E ≤ b) (N : PlaceNorm K E) {M : Submodule (𝓞 K) E} (hM : M.FG)
    (hSpanTop22 : Submodule.span K (M : Set E) = ⊤) :
    ∃ (u : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, u a ∈ M) ∧ 0 < N₀ ∧ (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * u.repr s a)) ∧
      (∀ a w, N.toFun w (u a) ≤ lam a) ∧ (∀ a w s, w (u.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ (jump2 G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump2 G b ∧
      C ≤ (jump2 G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump2 G b := by
  have hD := one_le_abs_discr2 K
  obtain ⟨ι, hι, v, lam, N₀, C, hReductionBound, hAuxBound, hN₀, hC⟩ :=
    reduced_basis_of_rank_le hG hd (finrank K E) hm K rfl E rfl N M hM hSpanTop22
  obtain ⟨hvAux, hLamBound, hOneLe, hint, hBounded, hDual⟩ := hReductionBound
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis v).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := G^[18 * finrank K E + 1] b
  set D : ℝ := ((discr K).natAbs : ℝ)
  have hStepBound := iterate_sq_le_jump hG hm
  have hQuadPowLeJump : ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) ≤ (jump2 G b : ℕ) * D ^ jump2 G b :=
    mul_pow_mono_of_one_le hD hStepBound
  have hPowLeQuad : (c₀ : ℝ) * D ^ c₀ ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) :=
    mul_pow_mono_of_one_le hD (by nlinarith)
  have hCNonneg : (0 : ℝ) ≤ C := by linarith
  refine ⟨v.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, by omega, fun s hs a => ?_,
    fun a w => ?_, fun a w s => ?_, le_trans hN₀ (hPowLeQuad.trans hQuadPowLeJump), ?_⟩
  · rw [Basis.reindex_apply]; exact hvAux _
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (hBounded _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := hDual (e.symm a) w s
    rw [le_div_iff₀ (hLamBound (e.symm a))] at h
    calc w (v.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (v.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h hCNonneg
      _ = C ^ 2 * N.toFun w s := by ring
  · have h1 : C ^ 2 ≤ ((c₀ : ℝ) * D ^ c₀) ^ 2 := pow_le_pow_left₀ hCNonneg hC 2
    have h2 : ((c₀ : ℝ) * D ^ c₀) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : (c₀ : ℝ) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : D ^ (c₀ * 2) ≤ D ^ (c₀ ^ 2 + 2 * c₀) := pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact h1.trans (h2.trans hQuadPowLeJump)

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
