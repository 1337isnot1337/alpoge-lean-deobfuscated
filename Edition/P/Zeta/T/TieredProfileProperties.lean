/- Reading edition
Establishes that row window indicators are cellwise constant measurable zero–one
functions, and that iterated tiered profiles are monotone, bounded, decomposable at each
step and dominated by the tiered weight.
-/

module
public import P.Zeta.T.TieredSupplyProfiles
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {g : ExtendedGridPoint} {i₀ kl logTwoSteps m : ℕ}

private theorem eq_of_mem_grid_cells {g : ExtendedGridPoint} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.schemeTensor i) (h' : μ ∈ g.schemeTensor i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.schemeTensor a → μ ∈ g.schemeTensor b → False := by
    intro a b hab ha hb
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.etaPos.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.betaPos.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sum_eq_ite_of_mem_cell {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.schemeTensor i')
    (hz : ∀ i, μ ∉ g.schemeTensor i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (eq_of_mem_grid_cells hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((eq_of_mem_grid_cells hm hμ) ▸ hi)

private theorem rowWindow_eq_of_mem_cell {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.schemeTensor i') :
    rowWindow g i₀ kl logTwoSteps k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold rowWindow
  rw [sum_eq_ite_of_mem_cell hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem rowWindow_eq_zero_of_not_mem {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.schemeTensor i) :
    rowWindow g i₀ kl logTwoSteps k row j μ = 0 := by
  unfold rowWindow
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem rowWindow_zero_or_one (k row j : ℕ) (μ : ℝ) :
    rowWindow g i₀ kl logTwoSteps k row j μ = 0 ∨ rowWindow g i₀ kl logTwoSteps k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.schemeTensor i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [rowWindow_eq_of_mem_cell hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (rowWindow_eq_zero_of_not_mem hμ)

private theorem rowWindow_le_one (k row j : ℕ) (μ : ℝ) : rowWindow g i₀ kl logTwoSteps k row j μ ≤ 1 := by
  rcases rowWindow_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem rowWindow_mono {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    rowWindow g i₀ kl logTwoSteps k row j μ ≤ rowWindow g i₀ kl logTwoSteps k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.schemeTensor i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [rowWindow_eq_of_mem_cell hi', rowWindow_eq_of_mem_cell hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [rowWindow_eq_zero_of_not_mem hμ]
    exact zero_le

private theorem rowWindow_const_on_cell {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.schemeTensor i) (hμ' : μ' ∈ g.schemeTensor i) :
    rowWindow g i₀ kl logTwoSteps k row j μ = rowWindow g i₀ kl logTwoSteps k row j μ' := by
  rw [rowWindow_eq_of_mem_cell hμ, rowWindow_eq_of_mem_cell hμ']

private theorem measurable_rowWindow (k row j : ℕ) : Measurable (rowWindow g i₀ kl logTwoSteps k row j) := by
  unfold rowWindow
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem tierRatio_lt_one (m k : ℕ) : tierRatio m k < 1 := by
  unfold tierRatio
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem tierRatio_add_compl (m k : ℕ) : tierRatio m k + (1 - tierRatio m k) = 1 :=
  add_tsub_cancel_of_le (tierRatio_lt_one m k).le

private theorem tierRatio_antitone {m k k' : ℕ} (hk : k ≤ k') : tierRatio m k' ≤ tierRatio m k := by
  unfold tierRatio
  gcongr

private theorem iteratedTier_succ_eq (d row j : ℕ) (μ : ℝ) : iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 then
      tierRatio m (m - (d + 1)) + (1 - tierRatio m (m - (d + 1))) * rowWindow g i₀ kl logTwoSteps (m - (d + 1)) row j μ
    else iteratedTierProfile g i₀ kl logTwoSteps m d row j μ := rfl

private theorem iteratedTier_le_rowWindow (d row j : ℕ) (μ : ℝ) :
    iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ rowWindow g i₀ kl logTwoSteps m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [iteratedTier_succ_eq]
    split_ifs with h
    · calc _ ≤ tierRatio m (m - (d + 1)) + (1 - tierRatio m (m - (d + 1))) * 1 := by
            gcongr; exact rowWindow_le_one _ _ _ _
        _ = 1 := by rw [mul_one]; exact tierRatio_add_compl _ _
        _ = iteratedTierProfile g i₀ kl logTwoSteps m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem iteratedTier_le_one (d row j : ℕ) (μ : ℝ) : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ 1 :=
  (iteratedTier_le_rowWindow d row j μ).trans (rowWindow_le_one _ _ _ _)

private theorem iteratedTier_one_or_le_ratio (d row j : ℕ) (μ : ℝ) :
    iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 ∨ iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ tierRatio m (m - d) := by
  induction d with
  | zero =>
    show rowWindow g i₀ kl logTwoSteps m row j μ = 1 ∨ rowWindow g i₀ kl logTwoSteps m row j μ ≤ tierRatio m (m - 0)
    rcases rowWindow_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [iteratedTier_succ_eq]
    split_ifs with h
    · rcases rowWindow_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact tierRatio_add_compl _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (tierRatio_antitone (by omega)))

private theorem iteratedTier_eq_one_of_window (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : rowWindow g i₀ kl logTwoSteps k' row j μ = 1) : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 := by
  induction d with
  | zero =>
    show rowWindow g i₀ kl logTwoSteps m row j μ = 1
    exact le_antisymm (rowWindow_le_one _ _ _ _) (h ▸ rowWindow_mono (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [iteratedTier_succ_eq]
    split_ifs with hc
    · have hs : rowWindow g i₀ kl logTwoSteps (m - (d + 1)) row j μ = 1 :=
        le_antisymm (rowWindow_le_one _ _ _ _) (h ▸ rowWindow_mono hk' le_rfl μ)
      rw [hs, mul_one]; exact tierRatio_add_compl _ _
    · exact ht

private theorem iteratedTier_antitone_index (d row j : ℕ) (μ : ℝ) :
    iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ ≤ iteratedTierProfile g i₀ kl logTwoSteps m d row j μ := by
  induction d with
  | zero => exact rowWindow_mono le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [iteratedTier_succ_eq, iteratedTier_succ_eq]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1
      · by_cases h2 : iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact rowWindow_mono le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases iteratedTier_one_or_le_ratio d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((tierRatio_antitone (by omega)).trans le_self_add)
      · have h2 : ¬ iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (iteratedTier_le_one _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurable_iteratedTier (d row j : ℕ) : Measurable (iteratedTierProfile g i₀ kl logTwoSteps m d row j) := by
  induction d with
  | zero => exact measurable_rowWindow _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 then
          tierRatio m (m - (d + 1)) + (1 - tierRatio m (m - (d + 1))) * rowWindow g i₀ kl logTwoSteps (m - (d + 1)) row j μ
        else iteratedTierProfile g i₀ kl logTwoSteps m d row j μ := funext fun μ => iteratedTier_succ_eq d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (measurable_rowWindow _ _ _))) ih

private theorem iteratedTier_const_on_cell (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.schemeTensor i)
    (hμ' : μ' ∈ g.schemeTensor i) : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = iteratedTierProfile g i₀ kl logTwoSteps m d row j μ' := by
  induction d with
  | zero => exact rowWindow_const_on_cell hμ hμ'
  | succ d ih => rw [iteratedTier_succ_eq, iteratedTier_succ_eq, ih, rowWindow_const_on_cell hμ hμ']

private theorem rowWindow_of_high_cell {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.schemeTensor i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)) (hh : i₀ ≤ i') :
    rowWindow g i₀ kl logTwoSteps k row j μ = if row + j < k then 1 else 0 := by
  rw [rowWindow_eq_of_mem_cell hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem iteratedTier_of_high_cell {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.schemeTensor i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    iteratedTierProfile g i₀ kl logTwoSteps m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then tierRatio m (row + j) else 1 := by
  induction d with
  | zero =>
    show rowWindow g i₀ kl logTwoSteps m row j μ = _
    rw [rowWindow_of_high_cell hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [iteratedTier_succ_eq, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : tierRatio m (row + j) ≠ 1 := (tierRatio_lt_one _ _).ne
        have hDistConeLe : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, hDistConeLe, if_false, if_true, hl, and_false]
      · have hDistConeLe : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [rowWindow_of_high_cell hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, tierRatio_add_compl, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem rowWindow_admissible (hK : i₀ + logTwoSteps ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    ZeroEstimates.IsDecreasingProfile n (rowWindow g i₀ kl logTwoSteps k row) ∧ g.IsBandConstant (rowWindow g i₀ kl logTwoSteps k row) ∧
      ∀ j μ, rowWindow g i₀ kl logTwoSteps k row j μ = 0 ∨ rowWindow g i₀ kl logTwoSteps k row j μ = 1 := by
  refine ⟨⟨fun j => measurable_rowWindow k row j, ⟨1, fun j μ => rowWindow_le_one k row j μ⟩,
    fun j μ => rowWindow_mono le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => rowWindow_const_on_cell hμ hμ', fun j μ hμ => ?_⟩, fun j μ => rowWindow_zero_or_one k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.schemeTensor i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [rowWindow_eq_of_mem_cell hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact rowWindow_eq_zero_of_not_mem hμ
  · unfold rowWindow
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiLtK : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i hiLtK]

theorem iteratedTier_admissible (hK : i₀ + logTwoSteps ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    ZeroEstimates.IsDecreasingProfile n (iteratedTierProfile g i₀ kl logTwoSteps m d row) ∧ g.IsBandConstant (iteratedTierProfile g i₀ kl logTwoSteps m d row) ∧
      ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ rowWindow g i₀ kl logTwoSteps m row j μ := by
  have hs := rowWindow_admissible (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurable_iteratedTier d row j, ⟨1, fun j μ => iteratedTier_le_one d row j μ⟩,
    fun j μ => iteratedTier_antitone_index d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => iteratedTier_const_on_cell d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => iteratedTier_le_rowWindow d row j μ⟩
  · exact le_antisymm ((iteratedTier_le_rowWindow d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((iteratedTier_le_rowWindow d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem iteratedTier_step_split {k d row : ℕ} (hKAddSuccDEqM : k + (d + 1) = m) (hRowEq2 : row ≤ k) :
    iteratedTierProfile g i₀ kl logTwoSteps m d row = capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row + (1 - tierRatio m k) • unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) row ∧
    iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) row =
      capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row + (1 - tierRatio m k) • rowWindow g i₀ kl logTwoSteps k row ∧
    (∀ j μ, rowWindow g i₀ kl logTwoSteps k row j μ ≤ unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) row j μ) ∧
    (∀ j μ, capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row j μ ≤ tierRatio m k) ∧
    (∀ j μ, unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) row j μ ≠ 0 → capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row j μ = tierRatio m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, rowWindow g i₀ kl logTwoSteps k row j μ = 1 → iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 :=
    fun j μ h => iteratedTier_eq_one_of_window d row j μ (by omega) h
  have hRowEntryBound : ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≠ 1 → iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ tierRatio m k :=
    fun j μ h => ((iteratedTier_one_or_le_ratio d row j μ).resolve_left h).trans (tierRatio_antitone (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capAtRatio, unitWeightIndicator]
    by_cases ht : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, tierRatio_add_compl]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [iteratedTier_succ_eq, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capAtRatio]
    by_cases ht : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1
    · rw [if_pos ⟨hRowEq2, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases rowWindow_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold unitWeightIndicator
    rcases rowWindow_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold capAtRatio
    split_ifs with ht
    exacts [le_rfl, hRowEntryBound j μ ht]
  · unfold unitWeightIndicator at h
    unfold capAtRatio
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem iteratedTier_succ_of_lt_row {k d row : ℕ} (hKAddSuccDEqM : k + (d + 1) = m) (hRowEq2 : k < row) :
    iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) row = iteratedTierProfile g i₀ kl logTwoSteps m d row := by
  funext j μ
  rw [iteratedTier_succ_eq, if_neg (fun h => absurd h.1 (by omega))]

theorem iteratedTier_final_le_tieredWeight {κ : ℕ} (α : CoordIndex2 κ m) (j : ℕ) (μ : ℝ) :
    iteratedTierProfile g i₀ kl logTwoSteps m m α.2 j μ ≤ tieredWeight g i₀ kl logTwoSteps α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.schemeTensor i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold tieredWeight
    rw [sum_eq_ite_of_mem_cell hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, iteratedTier_of_high_cell hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold tierRatio
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (iteratedTier_le_rowWindow _ _ _ _).trans ?_
        rw [rowWindow_eq_of_mem_cell hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (iteratedTier_le_rowWindow _ _ _ _).trans (le_of_eq ?_)
      rw [rowWindow_eq_of_mem_cell hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (iteratedTier_le_rowWindow _ _ _ _).trans (le_of_eq (rowWindow_eq_zero_of_not_mem hμ)) |>.trans (zero_le)

end ZetaTheory.BlockIndex3.Supply
