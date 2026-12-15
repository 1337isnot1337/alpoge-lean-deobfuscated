/- Reading edition
Uses eventual nonnegativity, integrability of all exponentially weighted moments and
summability of their scaled series to establish integrability at a reduced decay rate.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates.LaplaceTheory

open Real MeasureTheory Filter Topology Set Nat

theorem integrableOn_of_summable_exp_moments {f : ℝ → ℝ} {a r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hpos : ∀ t, T < t → 0 ≤ f t)
    (hIntegrable26 : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ n * (f t * rexp (-a * t))) (Ioi 0))
    (hsum : Summable (fun n : ℕ =>
      ∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t)))) :
    IntegrableOn (fun t : ℝ => f t * rexp (-(a - r) * t)) (Ioi 0) := by
  set k : ℕ → ℝ → ℝ := fun n t => (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t)) with hk
  have hsum' : Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ), k n t) := hsum
  have hKIntegrableOn : ∀ n, IntegrableOn (k n) (Ioi 0) := fun n => by
    refine IntegrableOn.congr_fun ((hIntegrable26 n).const_mul (r ^ n / (n ! : ℝ))) (fun t _ => ?_)
      measurableSet_Ioi
    simp only [hk, mul_pow]
    ring
  have h0 : IntegrableOn (fun t : ℝ => f t * rexp (-a * t)) (Ioi 0) := by simpa using hIntegrable26 0
  have hsub : Ioc 0 T ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hTailSubsetPositive : Ioi T ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hT
  have hunion : Ioc 0 T ∪ Ioi T = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hT
  have hdisj : Disjoint (Ioc 0 T) (Ioi T) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact absurd h1.2 (not_le.2 h2)
  have hKNonneg2 : ∀ n, ∀ t ∈ Ioi T, 0 ≤ k n t := fun n t ht => by
    have hTPos15 : 0 < t := lt_of_le_of_lt hT ht
    exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hr hTPos15.le) n) (Nat.cast_nonneg _))
      (mul_nonneg (hpos t ht) (Real.exp_pos _).le)
  have hhead : Summable (fun n => ∫ t in Ioc 0 T, k n t) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (r * T)).mul_right
        (∫ t in Ioc 0 T, ‖f t * rexp (-a * t)‖)) (fun n => ?_)
    calc ‖∫ t in Ioc 0 T, k n t‖
        ≤ ∫ t in Ioc 0 T, (r * T) ^ n / (n ! : ℝ) * ‖f t * rexp (-a * t)‖ := by
          refine norm_integral_le_of_norm_le ((h0.mono_set hsub).norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hTPos15 : 0 < t := ht.1
          simp only [hk, norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg hr hTPos15.le) n)
            (Nat.cast_nonneg _))]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg hr hTPos15.le) (mul_le_mul_of_nonneg_left ht.2 hr) n)
            (Nat.cast_nonneg _)
      _ = (r * T) ^ n / (n ! : ℝ) * ∫ t in Ioc 0 T, ‖f t * rexp (-a * t)‖ :=
          integral_const_mul _ _
  have hsplit := fun n => setIntegral_union (f := k n) (μ := volume) hdisj measurableSet_Ioi
    ((hKIntegrableOn n).mono_set hsub) ((hKIntegrableOn n).mono_set hTailSubsetPositive)
  simp only [hunion] at hsplit
  have htail : Summable (fun n => ∫ t in Ioi T, k n t) :=
    (hsum'.sub hhead).congr (fun n => by rw [hsplit n]; exact add_sub_cancel_left _ _)
  have hExpProductEq : ∀ t, rexp (r * t) * (f t * rexp (-a * t)) = f t * rexp (-(a - r) * t) := by
    intro t
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hAESM : AEStronglyMeasurable (fun t : ℝ => f t * rexp (-(a - r) * t))
      (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ => rexp (r * t)).aestronglyMeasurable.mul
      h0.aestronglyMeasurable).congr (ae_of_all _ fun t => hExpProductEq t)
  have hIntTail : IntegrableOn (fun t : ℝ => f t * rexp (-(a - r) * t)) (Ioi T) := by
    refine ⟨hAESM.mono_measure (Measure.restrict_mono hTailSubsetPositive le_rfl), ?_⟩
    have hENormEqOn : EqOn (fun t => ‖f t * rexp (-(a - r) * t)‖ₑ)
        (fun t => ∑' n, ENNReal.ofReal (k n t)) (Ioi T) := by
      intro t ht
      have hs : HasSum (fun n => k n t) (f t * rexp (-(a - r) * t)) := by
        have he := NormedSpace.expSeries_div_hasSum_exp (r * t)
        rw [← Real.exp_eq_exp_ℝ] at he
        rw [← hExpProductEq t]
        exact he.mul_right _
      have hft : 0 ≤ f t * rexp (-(a - r) * t) :=
        mul_nonneg (hpos t ht) (Real.exp_pos _).le
      simp only
      rw [Real.enorm_eq_ofReal hft, ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n => hKNonneg2 n t ht) hs.summable]
    show ∫⁻ t in Ioi T, ‖f t * rexp (-(a - r) * t)‖ₑ < ⊤
    rw [setLIntegral_congr_fun measurableSet_Ioi hENormEqOn,
      lintegral_tsum (fun n => ((hKIntegrableOn n).mono_set hTailSubsetPositive).aemeasurable.ennreal_ofReal)]
    have hl : ∀ n, ∫⁻ t in Ioi T, ENNReal.ofReal (k n t) =
        ENNReal.ofReal (∫ t in Ioi T, k n t) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal ((hKIntegrableOn n).mono_set hTailSubsetPositive)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hKNonneg2 n t ht)).symm
    simp_rw [hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => setIntegral_nonneg measurableSet_Ioi (fun t ht => hKNonneg2 n t ht)) htail]
    exact ENNReal.ofReal_lt_top
  have hIntHead : IntegrableOn (fun t : ℝ => f t * rexp (-(a - r) * t)) (Ioc 0 T) := by
    have hb : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖rexp (r * t)‖ ≤ rexp (r * T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hr)
    exact IntegrableOn.congr_fun ((h0.mono_set hsub).bdd_mul
      (by fun_prop : Continuous fun t : ℝ => rexp (r * t)).aestronglyMeasurable hb)
      (fun t _ => hExpProductEq t) measurableSet_Ioc
  rw [← hunion]
  exact hIntHead.union hIntTail

end ZeroEstimates.LaplaceTheory
