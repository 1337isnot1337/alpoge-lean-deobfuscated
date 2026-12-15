/- Reading edition
Bounds the scheme sum from below by a scaled functional of a supported step function minus
an explicit error depending on the breakpoint count and block spacing.
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums
public import P.Zeta.S.ShiftedLogStepFunctionIntegrability
public import P.Zeta.E.ExponentialIntegralSubstitutionBound
public import P.Zeta.S.ShiftedBlockCorrelationEstimate

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ZetaTheory.LogBlockApproximation

open ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_comparison_le (E : ZeroDensityData2 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : ZeroDensityData2.DepthProfile L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.bandScale (E.index7 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (hConstOffBreakpoints : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hLogInterval : ∀ σ j, j < E.index7 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v) →
      ∀ μ ∈ E.bandSet j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * singlePrimeCorrelation E.P E.Frame2 Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.bandScale (E.index7 - E.m₁) / E.P *
          ((J + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.weightedShiftCorrelation c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1) with hC
  set muT : ℝ := E.bandScale (E.index7 - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.index7 then E.bandWidth * E.bandScale j * (c (E.Frame2 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
    linarith
  have hFactorNonneg : 0 ≤ E.bandWidth := mul_nonneg (by linarith) E.g.etaPos.le
  have hCNonneg : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) hFactorNonneg) (by positivity)
  have hExpScaleNonneg : 0 ≤ muT := (mul_pos E.g.betaPos (Real.exp_pos _)).le
  have hTNonneg : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hFactorNonneg (mul_pos E.g.betaPos (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have hFiveLeP : (5 : ℝ) ≤ E.P := by exact_mod_cast E.primeBound
  have hSumLe : a₀ * singlePrimeCorrelation E.P E.Frame2 Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.Frame2 ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold singlePrimeCorrelation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact weighted_integral_le_log_pullback (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.Frame2 ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (integrableOn_shifted_log_product (b := k * Real.log E.P) ha E.g.betaPos (hConstOffBreakpoints τ)
        (hConstOffBreakpoints (E.Frame2 ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have hIntegralLe : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.Frame2 ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.index7, T k τ j + 4 * (n : ℝ) ^ 2 * muT * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have hOneLeK11 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := shifted_correlation_le_block_sum E ha (c := c) hg0 hgn hsupp hs hConstOffBreakpoints hLogInterval hOneLeK11 τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j ≤ E.weightedShiftCorrelation c := by
    have hIdx : E.weightedShiftCorrelation c = ∑ k ∈ Finset.Icc 1 E.index7, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j := by
      unfold weightedShiftCorrelation
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.index7, ∑ j ∈ Finset.range E.index7, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.index7, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => hTNonneg k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.index7, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have hOneLeK11 : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have hLtK : E.index7 < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨hOneLeK11, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.hFiberBound2
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ automorphism2 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * muT * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * muT / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have hrLeFifth : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) hFiveLeP
    have hGeomSumLe : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * muT * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * muT * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * muT * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left hGeomSumLe hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * muT / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * singlePrimeCorrelation E.P E.Frame2 Z U g ≤ E.weightedShiftCorrelation c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * muT / E.P * C := by
    refine hSumLe.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.Frame2 ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.index7, T k τ j + 4 * (n : ℝ) ^ 2 * muT * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => hIntegralLe k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7, T k τ j +
            ∑ k ∈ R, ∑ automorphism2 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * muT * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end ZetaTheory.LogBlockApproximation
