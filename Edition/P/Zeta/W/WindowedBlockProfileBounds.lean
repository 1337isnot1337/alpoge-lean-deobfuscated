/- Reading edition
Combines measurability, support, lower, total variation, mean oscillation, and exponential
weight estimates for windowed step-profile sums, and bounds individual shifted step
profiles by indicator sums and damped interval integrals.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import P.Zeta.W.WindowedBlockBasicBounds
public import P.Zeta.W.WindowedBlockInteriorLowerBound
public import P.Zeta.W.WindowedBlockVariationBound
public import P.Zeta.I.IntervalMeanOscillationBound
public import P.Zeta.W.WindowIndexExponentialSumBound
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

theorem windowedBlock_bounds_and_variation {η β a Δ : ℝ} (hη : 0 < η) (hEtaLeBeta : η ≤ β) (hBetaLe6 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (hPsiNonneg : ∀ k, 0 ≤ ψ k)
    (hPsiEqBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (dampedBlockSum η β a Δ ψ) ∧
      (∀ u, 0 ≤ dampedBlockSum η β a Δ ψ u ∧ dampedBlockSum η β a Δ ψ u ≤ profileSum η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → dampedBlockSum η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * profileSum η β ψ ≤ dampedBlockSum η β a Δ ψ u) ∧
      eVariationOn (dampedBlockSum η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * profileSum η β ψ) ∧
      profileSum η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, dampedBlockSum η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |dampedBlockSum η β a Δ ψ u - (∫ v in a..a + Δ, dampedBlockSum η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, dampedBlockSum η β a Δ ψ v ∧
      ∑ s ∈ blockIndices η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := WindowedBlock.windowedBlock_basic_bounds hη hEtaLeBeta hBetaLe6 hΔ ha hPsiNonneg hPsiEqBeta
  have hInterior : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * profileSum η β ψ ≤ dampedBlockSum η β a Δ ψ u := fun u h1 h2 =>
    WindowedBlock.windowedBlock_interior_lower_bound hη hEtaLeBeta hBetaLe6 hΔ ha hPsiNonneg hPsiEqBeta u h1 h2
  obtain ⟨m1, hm1⟩ := WindowedBlock.integral_lower_and_oscillation_bound hη hEtaLeBeta hBetaLe6 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) hInterior
  exact ⟨hm, hb, hsupp, hInterior, WindowedBlock.windowedBlock_eVariationOn_le hη hEtaLeBeta hBetaLe6 hΔ ha hPsiNonneg hPsiEqBeta, m1, hm1,
    WindowedBlock.sum_exp_windowIndices_le hη hEtaLeBeta hBetaLe6 ha⟩

theorem intervalIntegral_le_integral_of_le {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem shiftedStep_le_indicator_sum {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (hPsiNonneg : ∀ k, 0 ≤ ψ k)
    (hPsiEqBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    shiftedStepFunction η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hPsiNonneg k) _
  unfold shiftedStepFunction
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases hPsiNonzero : ψ j = 0
    · rw [hPsiNonzero]; exact hG
    have hFloorMulLe : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => hPsiNonzero (hPsiEqBeta j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have hjMem : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => hPsiNonneg k) _) hjMem
  · exact hG

theorem shiftedStep_support_and_integrals {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (hPsiNonneg : ∀ k, 0 ≤ ψ k) (hPsiEqBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ blockIndices η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, shiftedStepFunction η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ shiftedStepFunction η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, shiftedStepFunction η ψ s u ≤ η * profileSum η β ψ ∧
      ∫ u in (0 : ℝ)..T, shiftedStepFunction η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * profileSum η β ψ) := by
  have hsupp : ∀ u, shiftedStepFunction η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold shiftedStepFunction at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have hFloorMulLe : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (hPsiEqBeta _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ shiftedStepFunction η ψ s u := fun u => by
    unfold shiftedStepFunction
    split_ifs
    · exact hPsiNonneg _
    · exact le_rfl
  have hMeas : Measurable (shiftedStepFunction η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have hIntegrableK : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have hGInt : Integrable G := integrable_finsetSum _ fun k _ => hIntegrableK k
  have hIntegralG : ∫ u, G u = η * profileSum η β ψ := by
    rw [integral_finsetSum _ fun k _ => hIntegrableK k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold profileSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := shiftedStep_le_indicator_sum hη hPsiNonneg hPsiEqBeta s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← hIntegralG]
    exact intervalIntegral_le_integral_of_le hMeas.aestronglyMeasurable hGInt hnn hle T
  · rw [← hIntegralG, ← integral_const_mul]
    refine intervalIntegral_le_integral_of_le (f := fun u => shiftedStepFunction η ψ s u * Real.exp (-u))
      (hMeas.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (hGInt.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show shiftedStepFunction η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : shiftedStepFunction η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hPsiNonneg k) _)
    calc shiftedStepFunction η ψ s u * Real.exp (-u) ≤ shiftedStepFunction η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * shiftedStepFunction η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end ZetaTheory.TargetApprox
