/- Reading edition
Establishes measurability, support and integral bounds for logarithmic windows built from
shaved tent functions, and relates their single layer profiles to dyadic leaves.
-/

module
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ShavedTentWindows
open ZeroEstimates

theorem logWindowWeight_mem_Icc {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold logWindowWeight
  split_ifs
  · exact normalized_window_mem_unit_interval (iteratedBump_isRadialMollifier (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem log_window_eq_zero_above {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) h₀) * h₀) ≤ μ) :
    logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold logWindowWeight
  simp only [hμ0, ↓reduceIte]
  apply normalized_window_zero_outside (iteratedBump_isRadialMollifier (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + windowRadius (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + windowRadius (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (windowRadius (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem log_window_integral_bounds {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) h₀) * h₀) with ht
  have hTNonneg : 0 ≤ t := by positivity
  set φ := logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := logWindowWeight_mem_Icc (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, logWindowWeight, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (log_window_eq_zero_above hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [hTNonneg]

theorem measurable_log_window (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold logWindowWeight
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (normalizedWindowSum (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem single_layer_decreasing_and_le_one {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    IsDecreasingProfile 1 (singleLayerProfile fun μ => (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((singleLayerProfile (fun μ => (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := logWindowWeight_mem_Icc (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [singleLayerProfile]
    split_ifs
    · exact (measurable_log_window ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [singleLayerProfile]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [singleLayerProfile]
  · intro n hn
    simp [singleLayerProfile, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [singleLayerProfile, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [singleLayerProfile]

theorem log_window_same_endpoints (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold logWindowWeight normalizedWindowSum
  simp

theorem has_leaves_of_same_endpoints (w : Setup2) (ω : PrimeWeights2) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
      (clippedAffineRamp (2 ^ h) α (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have hPrimeIndexedFunction : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
      (clippedAffineRamp (2 ^ h) α (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [log_window_same_endpoints, clippedAffineRamp, singleLayerProfile, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [hPrimeIndexedFunction]
  intro X _
  exact (w.approx_zero_weights ω hS 1 _).mono hB he

theorem dyadic_split_single_layer_eq_leaves {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((singleLayerProfile (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [singleLayerProfile, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', clippedAffineRamp, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [singleLayerProfile, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end ZeroEstimates.ShavedTentWindows
