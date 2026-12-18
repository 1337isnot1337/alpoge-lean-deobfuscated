/- Reading edition
Compares canonical configurations of admissible paths with products of regular staircase
configurations, using Gaussian-type quadratic bounds to show pair expectations remain
eventually bounded uniformly in the dyadic level.
-/

module

public import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2
public import P.Auxiliary.E.ExplicitConfigExpectationBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem log_class_word_count_le (Y : ConfigPartition BinaryIndex) : logClassWordCount Y I j ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) := by
  have hc : (univ.image (CMFieldProperties2.component2 (I := I) (j := j) Y)).card ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (BinaryAssignment I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [logClassWordCount, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (CMFieldProperties2.component2 (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem sum_mul_diff_eq_summation_by_parts {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def reg2 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : Compatibility (Fin (N i)) :=
  fiberSumTensor (Fin (N i)) (fun α => if α ≤ i then e α * dyadicScale j else 0)
    (-(e i * dyadicScale j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem exists_monotone_reg_decomposition (hx : IsAdmissible I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties2 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I))) ∧
      (canonicalConfig I j x).Reaches ((Compatibility.stack (reg2 e N j)).comap2 f) ∧
      (Compatibility.basis2 _).Reaches ((Compatibility.stack (reg2 0 N j)).comap2 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := exists_lp_isometry_of_opposite_pairs fun _ => pos_of_mem_minimal_breakpoints (x := x)
  have hP : x.IsFinitelyAdapted := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → ConfigPartition BinaryIndex := Fin.snoc (x ∘ e) ⊤
  have hYCastSucc : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have hYMonotone : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [hYCastSucc, hYCastSucc]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have hYZeroEqBot : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, hYCastSucc, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := exists_partition_chain_coordinates hj Y hYMonotone (hYZeroEqBot ▸ bot_le) (by simp [Y])
  have hLogTermNonneg : ∀ Z : ConfigPartition BinaryIndex, 0 ≤ logClassWordCount Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, refines_of_deterministic (breakpointConfig_isDeterministic I j x (minimalBreakpoints x))
    ((IsDeterministic.stack fun i => fiberSumTensor_isDeterministic _ _ _).comap2 f) ?_ ?_ ?_, refines_of_deterministic (IsDeterministic.basis2 _)
    ((IsDeterministic.stack fun i => fiberSumTensor_isDeterministic _ _ _).comap2 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [hLogTermNonneg (Y i.succ), log_class_word_count_le (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [Compatibility.comap2, Compatibility.stack, reg2, fiberSumTensor, canonicalConfig, breakpointConfig]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show CMFieldProperties2.component2 _ β = CMFieldProperties2.component2 _ β'
    rw [← hYCastSucc]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [Compatibility.comap2, Compatibility.stack, reg2, fiberSumTensor, canonicalConfig, breakpointConfig, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := sum_mul_diff_eq_summation_by_parts e he0 (fun m => logClassWordCount (Y m) I j) (by simp [Y, log_class_word_count_top])
    simp only [hYCastSucc] at hs
    show -scaledPathLogCount x I j ≤ ∑ i, -(e i * dyadicScale j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [scaled_path_log_count_eq_sum hP e he he0 (hE ▸ breakpoints_valid_of_adapted hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, hYCastSucc]; ring)
  · simp [Compatibility.comap2, Compatibility.stack, reg2, fiberSumTensor, Compatibility.basis2]

private theorem reg_weight_mem_Icc {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * dyadicScale j else 0) ∈ Set.Icc 0 (e i * dyadicScale j) := by
  have hw := (variance_pos j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem stack_reg_pair_ex_le_prod (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (hOneLeE4 : Monotone e')
    (hTPrimeNeZero : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (pair2 s (Compatibility.stack (reg2 e N j)) (Compatibility.stack (reg2 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (stack_pair_ex_le_prod F hs.le hG (fun i => fiberSumTensor_isDeterministic _ _ _) fun i => fiberSumTensor_isDeterministic _ _ _).trans
    (prod_le_prod₀ (fun i _ => WeightedTensor.ex_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (variance_pos j).le
  refine (pair_diagonal_ex_le_exp_sq F (mul_nonneg (h0 i) hw) (mul_nonneg (hTPrimeNeZero i) hw) (reg_weight_mem_Icc he h0 j i)
    (reg_weight_mem_Icc hOneLeE4 hTPrimeNeZero j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * dyadicScale j - e i * dyadicScale j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, dyadic_scale_sq2]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem exists_canonical_pair_ex_bound (F : Flat) (hx : IsAdmissible I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (pair2 s (Compatibility.basis2 _) (canonicalConfig I j x)).ex F G ≤ B ∧
      (pair2 s (canonicalConfig I j x) (Compatibility.basis2 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := exists_monotone_reg_decomposition hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (BinaryAssignment I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := CMFieldProperties2.nonempty_of_card_le2 hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((pair_mono hq hp).ex_le F hG).trans ((pair_comap_equiv_ex_eq F f _ _).trans_le ?_)
    exact (stack_reg_pair_ex_le_prod F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((pair_mono hp hq).ex_le F hG).trans ((pair_comap_equiv_ex_eq F f _ _).trans_le ?_)
    exact (stack_reg_pair_ex_le_prod F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem eventually_pair_ex_bounded (F : Flat) {x y : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (hy : IsAdmissible I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (pair2 s (canonicalConfig I j y) (canonicalConfig I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exists_canonical_pair_ex_bound F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exists_canonical_pair_ex_bound F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := pair_add_reaches_product (s / 2) (s / 2) (canonicalConfig I j y) (canonicalConfig I j x)
  rw [add_halves] at h
  refine (h.ex_le F hs).trans ?_
  rw [WeightedTensor.ex_mul, ex_shift]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (WeightedTensor.ex_nonneg _ _ _)
    ((WeightedTensor.ex_nonneg _ _ _).trans (hB j hj).1)

end AuxiliaryTheory.PlanarValuation.Transfer2
