/- Reading edition
Uses evaluation rows and shift matrices to bound submodule dimensions by sums over
finitely many projective points through products of linear factors, giving cofinite
estimates and growth limits for shift-stable families.
-/

module
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LinearProducts
open SubmoduleModel.Sub FiniteRankModel Truncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem map_le_map_map_of_mul_eq_smul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SubmoduleModel.Sub.map_map2, h]
  have : act2 M.W u x = c⁻¹ • act2 M.W (c • u) x := by rw [arithmeticAction_smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem eval_row_mul_shift_matrix (p : K × K) (α β : K) (e : ℕ) :
    evalRow p (e + 1) * shiftMatrix α β e = (α * p.1 + β * p.2) • evalRow p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [mul_shiftMatrix_apply, evalRow, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem evalRow_smul (c : K) (p : K × K) (e : ℕ) : evalRow (c • p) e = c ^ (e - 1) • evalRow p e := by
  ext _ ⟨i, hi⟩
  simp only [evalRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem comap_shiftMatrix_bot {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : comap2 (shiftMatrix α β e) (⊥ : M.Sub _) = ⊥ := by
  refine shiftMatrix_eq_multMatrix α β e ▸ comap_multMatrix_bot (fun hq => h ?_) e 1 (natDegree_linear_le_one α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem perp_pair_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem dim_eq_eval_add_comap_shift {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    size2 A = size2 (M := M) (A.map (evalRow p (e + 1))) + size2 (M := M) (A.comap2 (shiftMatrix p.2 (-p.1) e)) := by
  have hL := dim_eq_map_add_ker (shiftMatrix p.2 (-p.1) e) (A.comap2 (shiftMatrix p.2 (-p.1) e))
  rw [comap_shiftMatrix_bot (perp_pair_ne_zero hp), inf_bot_eq, dim_bot, add_zero, SubmoduleModel.Sub.map_comap_eq2, inf_comm,
    ← comap_evalRow_bot_eq_map_shiftMatrix hp] at hL
  rw [hL]
  exact dim_eq_map_add_ker _ A

theorem map_eval_comap_shift_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap2 (shiftMatrix α β e)).map (evalRow p e) ≤ A.map (evalRow p (e + 1)) :=
  (map_le_map_map_of_mul_eq_smul h (eval_row_mul_shift_matrix p α β e) _).trans (map_mono2 _ ((SubmoduleModel.Sub.gc_map_comap2 _).l_u_le A))

theorem monotone_eval_image {a : StructuralData M} (h : a.IsShiftStable) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (evalRow p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (map_le_map_map_of_mul_eq_smul hαβ (eval_row_mul_shift_matrix p α β e) _).trans (map_mono2 _ (h α β e))

theorem pointToModel_det_ne_zero {s s' : OnePoint K} (h : s' ≠ s) : (point2 s).2 * (point2 s').1 + -(point2 s).1 * (point2 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [point2, ← sub_eq_add_neg, sub_eq_zero]

theorem eventually_linearForm_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (point2 s).1 + β * (point2 s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun hNe => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := pointToModel_det_ne_zero hNe
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (point2 s').2 * hs - (point2 s).2 * hs'
  · linear_combination (point2 s).1 * hs' - (point2 s').1 * hs

private theorem multMatrix_linear_mul_eq_shift_mul {α β : K} {q : K[X]} {m : ℕ} (hq : IsLinearProduct q m) {e : ℕ} :
    multMatrix ((C α * X + C β) * q) e (e + (m + 1)) = shiftMatrix α β (e + m) * multMatrix q e (e + m) := by
  rw [shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix (e' := e + m) _ (by have := hq.natDegree_le2; omega)]
  rfl

theorem IsLinearProduct.eventually_map_eval_comap_mult_le {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.comap2 (multMatrix q e (e + m))).map (evalRow (point2 s) e) ≤ A.map (evalRow (point2 s) (e + m)) := by
  induction h generalizing e with
  | one => simp [mulMatrix_one]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (eventually_linearForm_ne_zero h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [multMatrix_linear_mul_eq_shift_mul hq, ← comap_comap2]
    exact (hs _).trans (map_eval_comap_shift_le hl A)

theorem exists_poly_dim_le_sum_eval_add (T : Finset (OnePoint K)) : ∃ q, IsLinearProduct q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), size2 A ≤ ∑ s ∈ T, size2 (M := M) (A.map (evalRow (point2 s) e')) +
      size2 (M := M) (A.comap2 (multMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [mulMatrix_one]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (perp_pair_ne_zero (pointToModel_ne_zero s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, dim_eq_eval_add_comap_shift (pointToModel_ne_zero s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact dim_strictMono.monotone (map_eval_comap_shift_le (pointToModel_det_ne_zero (ne_of_mem_of_not_mem ht hs)) A)
    · rw [comap_comap2, ← multMatrix_linear_mul_eq_shift_mul hq]

theorem dim_fin_zero (A : M.Sub (Fin 0)) : size2 A = 0 :=
  le_antisymm ((dim_strictMono.monotone le_top).trans (by simp [dim_top])) ENNReal.toReal_nonneg

theorem dim_le_sum_eval (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    size2 A ≤ ∑ s ∈ T, size2 (M := M) (A.map (evalRow (point2 s) T.card)) := by
  obtain ⟨q, -, H⟩ := exists_poly_dim_le_sum_eval_add (M := M) T
  simpa [dim_fin_zero] using H 0 _ (zero_add _).symm A

theorem dim_le_of_eventually_eval_le [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, size2 (M := M) (A.map (evalRow (point2 s) e)) ≤ ρ) : size2 A ≤ e * ρ := by
  have hi : {s | size2 (M := M) (A.map (evalRow (point2 s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (dim_le_sum_eval T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem dim_saturation_le_mul [Infinite K] {a : StructuralData M} (h : a.IsShiftStable) {ρ : ℝ}
    (homogeneousEvaluation : ∀ s e, size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ) (e : ℕ) : size2 (a.saturation2 e) ≤ e * ρ := by
  rw [saturation_eq_iSup_comap]
  exact dim_iSup_le_of_directed (directed_saturation_terms h e) fun x => dim_le_of_eventually_eval_le ((x.2.eventually_map_eval_comap_mult_le e).mono
    fun s hs => (dim_strictMono.monotone (hs _)).trans (homogeneousEvaluation s _))

theorem tendsto_zero_of_finset_sum_le {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_dim_genericFiber_of_growth {a : StructuralData M} (h : a.IsShiftStable) {ρ C : ℝ}
    (homogeneousEvaluation : ∀ s e, size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ size2 (a e)) :
    Tendsto (fun s => size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) cofinite (𝓝 ρ) := by
  have hV s := dim_iSup_le_of_directed (M := M) (monotone_eval_image h (pointToModel_ne_zero s)).directed_le (homogeneousEvaluation s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (dim_le_sum_eval T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      dim_strictMono.monotone (le_iSup (fun e => (a e).map (evalRow (point2 s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (tendsto_zero_of_finset_sum_le (fun s => sub_nonneg.2 (hV s)) hT)

end LinearProducts
end LocalModels
end AuxiliaryTheory
