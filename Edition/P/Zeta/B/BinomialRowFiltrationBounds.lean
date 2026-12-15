/- Reading edition
Studies truncations of the binomial row matrix, proves that its entries are bounded by
4^(2R), and combines this with recursive kernel filtration identities to bound degree
minus image degrees plus torsion sums.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints
public import P.Zeta.C.CoordinateFlagDefectDivideConquer
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

namespace RowFiltration

theorem binomial_row_entry_abs_le (radius8 j o : ℕ) (hj : j < 2 * radius8) (ho : o < 2 * radius8) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * radius8 - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * radius8 - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * radius8) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * radius8 - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * radius8 - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * radius8) := by
    have h : (2 * radius8 - j + o - 1).choose o ≤ 4 ^ (2 * radius8) :=
      calc (2 * radius8 - j + o - 1).choose o ≤ 2 ^ (2 * radius8 - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * radius8)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * radius8) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * radius8 - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * radius8 - j + o : ℕ) : ℤ))
      ≤ (((2 * radius8 - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * radius8) := by rw [mul_one]; exact hc

theorem clog_two_add_one_le_four_log (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have hLogTwoLower := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have hClogPredMulLogTwoLt : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hLogTwoLower) hp]

theorem size_log_cost_add_self_le (N : ℕ) (hN : 1 ≤ N) : sizeLogCost (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sizeLogCost
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def binomialRowsUnit (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.radius8)) × Unit) (Fin (2 * F.radius8) × Fin k) ℚ :=
  Matrix.of fun p rowIndex => F.binomialRowFactor a c p.1 rowIndex

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem truncated_rows_action_apply (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.radius8) × Fin k → W)
    (m : Fin (k * (2 * F.radius8))) :
    act2 W (F.binomialPrefixMatrix a c n) x m = if (m : ℕ) < n then act2 W (F.binomialRowFactor a c) x m else 0 := by
  rw [arithmeticAction_apply]
  split_ifs with h
  · rw [arithmeticAction_apply]; simp [binomialPrefixMatrix, h]
  · simp [binomialPrefixMatrix, h]

theorem rows_unit_action_apply (a : ℕ) (c : Fin k) (x : Fin (2 * F.radius8) × Fin k → W)
    (p : Fin (k * (2 * F.radius8)) × Unit) : act2 W (binomialRowsUnit F a c) x p = act2 W (F.binomialRowFactor a c) x p.1 := by
  simp [arithmeticAction_apply, binomialRowsUnit]

theorem single_row_action_apply (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) (x : Fin (2 * F.radius8) × Fin k → W)
    (u : Unit) : act2 W (F.binomialSingleRow a c n) x u = act2 W (F.binomialRowFactor a c) x n := by
  simp [arithmeticAction_apply, binomialSingleRow]

theorem diag_indicator_action_apply {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    act2 W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [arithmeticAction_apply]
  split_ifs with h <;> simp [h]

theorem truncated_rows_comap_bot_eq (a : ℕ) (c : Fin k) (n : ℕ) :
    SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.radius8)))) =
      SubmoduleModel.Sub.comap2 (binomialRowsUnit F a c) (SubmoduleModel.Sub.comap2 (Matrix.of fun p q : Fin (k * (2 * F.radius8)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    truncated_rows_action_apply, diag_indicator_action_apply, rows_unit_action_apply]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem truncated_rows_comap_succ (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) :
    SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.radius8)))) =
      SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c n) ⊥ ⊓ SubmoduleModel.Sub.comap2 (F.binomialSingleRow a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, truncated_rows_action_apply, single_row_action_apply, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem truncated_rows_zero (a : ℕ) (c : Fin k) : F.binomialPrefixMatrix a c 0 = 0 := by
  ext m rowIndex
  simp [binomialPrefixMatrix]

theorem kernel_filtration_zero (a : ℕ) (c : Fin k) : F.restrictedKernel a c 0 = F.S := by
  simp [restrictedKernel, truncated_rows_zero, SubmoduleModel.Sub.comap_zero2]

theorem kernel_filtration_succ (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) :
    F.restrictedKernel a c ((n : ℕ) + 1) = F.restrictedKernel a c n ⊓ SubmoduleModel.Sub.comap2 (F.binomialSingleRow a c n) (⊥ : A.M.Sub Unit) := by
  simp only [restrictedKernel]
  rw [truncated_rows_comap_succ, inf_assoc]

theorem kernel_filtration_map_eq_prefix_vanish (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.restrictedKernel a c n).map (binomialRowsUnit F a c) = vanishingPrefix (F.S.map (binomialRowsUnit F a c)) n := by
  unfold vanishingPrefix
  simp only [restrictedKernel]
  rw [truncated_rows_comap_bot_eq, SubmoduleModel.Sub.map_inf_comap]

theorem kernel_filtration_last_map_eq_bot (a : ℕ) (c : Fin k) :
    ((F.restrictedKernel a c (k * (2 * F.radius8))).map (binomialRowsUnit F a c) : A.M.Sub (Fin (k * (2 * F.radius8)) × Unit)) = ⊥ := by
  rw [kernel_filtration_map_eq_prefix_vanish]
  unfold vanishingPrefix
  have h : SubmoduleModel.Sub.comap2 (Matrix.of fun p q : Fin (k * (2 * F.radius8)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.radius8) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.radius8)) × Unit)) = ⊥ := by
    ext y
    simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, funext_iff, Pi.zero_apply, diag_indicator_action_apply]
    simp
  rw [h, inf_bot_eq]

theorem coord_proj_mul_rows_eq_single_row (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) :
    blockProjection (κ := Unit) n * binomialRowsUnit F a c = F.binomialSingleRow a c n := by
  ext u rowIndex
  simp [blockProjection, binomialRowsUnit, binomialSingleRow, Matrix.mul_apply]

theorem rows_unit_entries_bounded (a : ℕ) (c : Fin k) (h : entriesBoundedBy (F.binomialRowFactor a c) (4 ^ (2 * F.radius8))) :
    entriesBoundedBy (binomialRowsUnit F a c) (4 ^ (2 * F.radius8)) := fun p rowIndex => by
  simpa [binomialRowsUnit] using h p.1 rowIndex

theorem base_space_generated2 : A.Generated F.S := by
  unfold S jetStepSpace
  exact generated_stack fun v => generated_sigma_tensor2 fun i => (F.E.fin v).2 _

end RowFiltration

theorem binomial_rows_entries_bounded {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : entriesBoundedBy (F.binomialRowFactor a c) (4 ^ (2 * F.radius8)) := by
  intro n rowIndex
  have hn : (n : ℕ) / k < 2 * F.radius8 :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := RowFiltration.binomial_row_entry_abs_le F.radius8 rowIndex.1 ((n : ℕ) / k) rowIndex.1.2 hn _ (hu (F.cyclicNodeIndex c n) rowIndex.2)
  exact h

theorem degree_torsion_sum_bound : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (F : UniformNodeData A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.radius8)), d.deg ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.radius8)), tor d (F.restrictedKernel a c n) (F.binomialSingleRow a c n) ≤
        k * (2 * F.radius8 : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.radius8) : ℕ) * Real.log (2 * (k * (2 * F.radius8) : ℕ)) := by
  obtain ⟨C0, hConstantBound⟩ := flag_defect_le_const_mul
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := RowFiltration.base_space_generated2 F
  have hSn : ∀ n : ℕ, A.Generated (F.restrictedKernel a c n) := fun n => generated_inf hS (generated_comap _ generated_bot)
  have hper : ∀ n : Fin (k * (2 * F.radius8)), tor d (F.restrictedKernel a c n) (F.binomialSingleRow a c n) =
      (d.rationalVolume (F.restrictedKernel a c n) (RowFiltration.binomialRowsUnit F a c) -
          d.rationalVolume (F.restrictedKernel a c ((n : ℕ) + 1)) (RowFiltration.binomialRowsUnit F a c)) +
        d.rationalVolume (vanishingPrefix (F.S.map (RowFiltration.binomialRowsUnit F a c)) n) (blockProjection (κ := Unit) n) +
        (d.deg (F.restrictedKernel a c ((n : ℕ) + 1)) - d.deg (F.restrictedKernel a c n)) +
        d.deg ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.rationalVolume_mul_add_kernel (hSn n) (blockProjection (κ := Unit) n) (RowFiltration.binomialRowsUnit F a c)
    rw [RowFiltration.coord_proj_mul_rows_eq_single_row, ← RowFiltration.kernel_filtration_succ, RowFiltration.kernel_filtration_map_eq_prefix_vanish] at hmul
    simp only [tor]
    rw [← RowFiltration.kernel_filtration_succ]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.radius8)), (d.rationalVolume (F.restrictedKernel a c n) (RowFiltration.binomialRowsUnit F a c) -
      d.rationalVolume (F.restrictedKernel a c ((n : ℕ) + 1)) (RowFiltration.binomialRowsUnit F a c)) =
      d.rationalVolume (F.restrictedKernel a c 0) (RowFiltration.binomialRowsUnit F a c) -
        d.rationalVolume (F.restrictedKernel a c (k * (2 * F.radius8))) (RowFiltration.binomialRowsUnit F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.rationalVolume (F.restrictedKernel a c m) (RowFiltration.binomialRowsUnit F a c) -
      d.rationalVolume (F.restrictedKernel a c (m + 1)) (RowFiltration.binomialRowsUnit F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.rationalVolume (F.restrictedKernel a c m) (RowFiltration.binomialRowsUnit F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.radius8)), (d.deg (F.restrictedKernel a c ((n : ℕ) + 1)) - d.deg (F.restrictedKernel a c n)) =
      d.deg (F.restrictedKernel a c (k * (2 * F.radius8))) - d.deg (F.restrictedKernel a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.restrictedKernel a c (m + 1)) - d.deg (F.restrictedKernel a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.restrictedKernel a c m)) _)
  have hMappedSumBound : ∑ n : Fin (k * (2 * F.radius8)), d.rationalVolume (vanishingPrefix (F.S.map (RowFiltration.binomialRowsUnit F a c)) n)
      (blockProjection (κ := Unit) n) = successiveBlockVolume d (F.S.map (RowFiltration.binomialRowsUnit F a c)) := rfl
  rw [e1, e2, hMappedSumBound, RowFiltration.kernel_filtration_zero]
  have h0 : d.rationalVolume (F.restrictedKernel a c (k * (2 * F.radius8))) (RowFiltration.binomialRowsUnit F a c) = 0 :=
    d.rationalVolume_eq_zero_of_map_bot (hSn _) (RowFiltration.kernel_filtration_last_map_eq_bot F a c)
  have hlast : d.deg (F.restrictedKernel a c (k * (2 * F.radius8))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := RowFiltration.rows_unit_entries_bounded F a c (binomial_rows_entries_bounded F ha hu c)
  have hV := d.rationalVolume_le_of_entriesBoundedBy hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.radius8)) hnorm
  have hcard : Fintype.card (Fin (2 * F.radius8) × Fin k) + Fintype.card (Fin (k * (2 * F.radius8)) × Unit) =
      k * (2 * F.radius8) + k * (2 * F.radius8) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : FiniteRankModel.size2 (M := A.M) (F.S.map (RowFiltration.binomialRowsUnit F a c) :
      A.M.Sub (Fin (k * (2 * F.radius8)) × Unit)) ≤ ((k * (2 * F.radius8) : ℕ) : ℝ) := by
    calc FiniteRankModel.size2 (M := A.M) (F.S.map (RowFiltration.binomialRowsUnit F a c) : A.M.Sub (Fin (k * (2 * F.radius8)) × Unit))
        ≤ FiniteRankModel.size2 (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.radius8)) × Unit)) :=
          FiniteRankModel.dim_strictMono.monotone le_top
      _ = ((k * (2 * F.radius8) : ℕ) : ℝ) := by
          rw [FiniteRankModel.dim_top, A.mass]
          simp
  have hLogFourPowNonneg : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.radius8)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.rationalVolume F.S (RowFiltration.binomialRowsUnit F a c) ≤
      k * (2 * F.radius8 : ℕ) ^ 2 * Real.log 4 + 2 * sizeLogCost (k * (2 * F.radius8) + k * (2 * F.radius8)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg hLogFourPowNonneg
    have h2 : ((k * (2 * F.radius8) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.radius8)) =
        k * (2 * F.radius8 : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := hConstantBound A d Unit (k * (2 * F.radius8)) (F.S.map (RowFiltration.binomialRowsUnit F a c)) (generated_map _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.radius8) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.one_le_radius; omega)
  have hBlockLengthNonneg : (0 : ℝ) ≤ ((k * (2 * F.radius8) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLengthEstimate := RowFiltration.clog_two_add_one_le_four_log (k * (2 * F.radius8)) hN1
  have hEventualErrorBound := RowFiltration.size_log_cost_add_self_le (k * (2 * F.radius8)) hN1
  have hClogAddOneNonneg : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.radius8)) : ℕ) : ℝ) + 1 := by positivity
  have hMappedBound : successiveBlockVolume d (F.S.map (RowFiltration.binomialRowsUnit F a c)) ≤
      max C0 0 * ((k * (2 * F.radius8) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.radius8) : ℕ) : ℝ))) := by
    calc successiveBlockVolume d (F.S.map (RowFiltration.binomialRowsUnit F a c))
        ≤ C0 * ((k * (2 * F.radius8) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.radius8)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.radius8) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.radius8)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hBlockLengthNonneg) hClogAddOneNonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hLengthEstimate (mul_nonneg (le_max_right _ _) hBlockLengthNonneg)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.radius8) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.radius8) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.radius8) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.radius8) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.radius8) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.radius8) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end UniformNodeData

end ZetaTheory.Probabilistic
