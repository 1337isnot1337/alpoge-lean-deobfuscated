/- Reading edition
Bounds log class-word counts by 2^j times the log count of binary assignments. For j ≥ #I,
summation by parts gives diagonal stack decompositions for admissible path configurations.
For each pair of admissible paths and s > 0 the paired exponential is eventually bounded.
-/

module

public import P.Auxiliary.B.BreakpointSetsAndCanonicalConfigs
public import P.Auxiliary.D.DiagonalConfigPairEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem log_class_word_count_nonneg (Y : ConfigPartition BinaryIndex) : 0 ≤ logClassWordCount Y I j := Real.log_natCast_nonneg _

theorem log_class_word_count_le (Y : ConfigPartition BinaryIndex) : logClassWordCount Y I j ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) := by
  classical
  have h : #(univ.image (BalancedWord.classWord Y : BalancedWord I j → ClassWord I j)) ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (BinaryAssignment I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logClassWordCount]
  rcases Nat.eq_zero_or_pos #(univ.image (BalancedWord.classWord Y : BalancedWord I j → ClassWord I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem sum_mul_diff_eq_summation_by_parts {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def reg2 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : WeightedTensorFamily (Fin (N i)) :=
  diagonalConfig (Fin (N i)) (fun α => if α ≤ i then e α * dyadicScale j else 0)
    (-(e i * dyadicScale j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem exists_monotone_reg_decomposition (hx : IsAdmissible I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : BalancedWord I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I))) ∧
      (canonicalConfig I j x).Reaches ((WeightedTensorFamily.stack (reg2 e N j)).comap2 f) ∧ (WeightedTensorFamily.basis2 _).Reaches ((WeightedTensorFamily.stack (reg2 0 N j)).comap2 f) := by
  obtain ⟨n, e, he, h0, hE⟩ := exists_strictMono_enum_with_zero fun e (he : e ∈ minimalBreakpoints x) => pos_of_mem_minimal_breakpoints he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → ConfigPartition BinaryIndex := Fin.snoc (fun α => x (e α)) ⊤
  have hCastSucc : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have hLastTop : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have hZeroBot : Y 0 = ⊥ := (hCastSucc 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact hLastTop ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [hCastSucc, hCastSucc]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := exists_partition_chain_coordinates hj Y hY (hZeroBot ▸ bot_le) hLastTop
  have det : ∀ e', IsDeterministic ((WeightedTensorFamily.stack (reg2 e' N j)).comap2 f) fun ω l => f ω l.1 := fun e' =>
    (IsDeterministic.stack fun i => diagonal_config_deterministic _ _ _).comap2 f
  have word : ∀ {e' ω ω'}, (∀ l, ((WeightedTensorFamily.stack (reg2 e' N j)).comap2 f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : minimalBreakpoints x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : minimalBreakpoints x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((WeightedTensorFamily.stack (reg2 e N j)).comap2 f).d ⟨i, some α⟩ = (canonicalConfig I j x).d (some u) := fun u α i hα hi => by
    simp only [WeightedTensorFamily.comap2, WeightedTensorFamily.stack, reg2, diagonalConfig, canonicalConfig, breakpointConfig, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, refines_of_deterministic (partition_sample_deterministic _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    refines_of_deterministic (IsDeterministic.basis2 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, log_class_word_count_le (I := I) (j := j) (Y i.castSucc), log_class_word_count_nonneg (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.classWord (x u) = ω'.classWord (x u)
      rw [← hα, ← hCastSucc]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -scaledPathLogCount x I j = ∑ i, -(e i * dyadicScale j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [scaled_path_log_count_eq_sum hx.1.1 e he h0 (hE.symm ▸ breakpoints_valid_of_adapted hx.1.1)]
    simp only [← hCastSucc, Fintype.card_fin, hN]
    rw [← sum_mul_diff_eq_summation_by_parts e h0 (fun i => logClassWordCount (Y i) I j) (by rw [hLastTop, log_class_word_count_top]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [WeightedTensorFamily.basis2, WeightedTensorFamily.comap2, WeightedTensorFamily.stack, reg2, diagonalConfig]

private theorem reg_weight_mem_Icc {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * dyadicScale j else 0) ∈ Set.Icc 0 (e i * dyadicScale j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (dyadicScale_pos j).le, mul_le_mul_of_nonneg_right (he h) (dyadicScale_pos j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (dyadicScale_pos j).le⟩

private theorem stack_reg_pair_ex_le_prod (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (hMonoE2 : Monotone e') (hNonnegE2 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (pair2 s (WeightedTensorFamily.stack (reg2 e N j)) (WeightedTensorFamily.stack (reg2 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (stack_pair_ex_le_prod F hs.le hG (fun i => diagonal_config_deterministic _ _ _) fun i => diagonal_config_deterministic _ _ _).trans
    (prod_le_prod₀ (fun i _ => WeightedTensor.ex_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (pair_diagonal_ex_le_exp_sq F (mul_nonneg (h0 i) (dyadicScale_pos j).le) (mul_nonneg (hNonnegE2 i) (dyadicScale_pos j).le)
    (reg_weight_mem_Icc he h0 j i) (reg_weight_mem_Icc hMonoE2 hNonnegE2 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, dyadic_scale_sq2]
  field_simp
  ring

private theorem exists_canonical_pair_ex_bound (F : Flat) (hx : IsAdmissible I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (pair2 s (WeightedTensorFamily.basis2 _) (canonicalConfig I j x)).ex F G ≤ B ∧ (pair2 s (canonicalConfig I j x) (WeightedTensorFamily.basis2 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := exists_monotone_reg_decomposition hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (BinaryAssignment I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (BalancedWord.nonempty_of_card_le2 hj).map f
  constructor
  · refine (WeightedTensor.Reaches.ex_le F (pair_mono h₂ h₁) hG).trans ?_
    rw [pair_comap_equiv_ex_eq]
    simpa using stack_reg_pair_ex_le_prod F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (WeightedTensor.Reaches.ex_le F (pair_mono h₁ h₂) hG).trans ?_
    rw [pair_comap_equiv_ex_eq]
    simpa using stack_reg_pair_ex_le_prod F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem eventually_pair_ex_bounded (F : Flat) {x y : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (hy : IsAdmissible I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (pair2 s (canonicalConfig I j y) (canonicalConfig I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exists_canonical_pair_ex_bound F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exists_canonical_pair_ex_bound F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := WeightedTensor.Reaches.ex_le F (pair_add_reaches_product (s / 2) (s / 2) (canonicalConfig I j y) (canonicalConfig I j x)) hs
  rw [add_halves, WeightedTensor.ex_mul, ex_shift] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (WeightedTensor.ex_nonneg _ _ _) ((WeightedTensor.ex_nonneg _ _ _).trans (hB j hj).1))

end AuxiliaryTheory.PlanarValuation.Transfer2
