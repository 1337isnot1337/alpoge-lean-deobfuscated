/- Reading edition
Bounds shifted correlations of half-twisted test functions by e^{−a/2} times L² masses,
with geometric sum and integrability lemmas, yielding an explicit formula comparison up to
a quadratic error.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace TwistCorrelation

theorem exists_abs_le_of_bv_and_support {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) :
    ∃ M : ℝ, ∀ u, |g u| ≤ M := by
  refine ⟨|g 0| + (eVariationOn g (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h2 : dist (g u) (g 0) ≤ (eVariationOn g (Set.Icc 0 T)).toReal := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hbv (eVariationOn.edist_le g hu h0)
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (g u) (g 0)
    linarith
  · rw [hz u hu, abs_zero]
    exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

theorem abs_sq_le_sq_of_abs_le {x M : ℝ} (h : |x| ≤ M) : |x ^ 2| ≤ M ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

theorem intervalIntegrable_of_bounded {g : ℝ → ℝ} (hg : Measurable g) (M : ℝ)
    (hM : ∀ u, |g u| ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      show ‖g u‖ ≤ |M|
      rw [Real.norm_eq_abs]
      exact (hM u).trans (le_abs_self M))

theorem integral_shift_sq_le {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) (a : ℝ) :
    ∫ u in (0 : ℝ)..T, g (u - a) ^ 2 ≤ ∫ u in (0 : ℝ)..T, g u ^ 2 := by
  have hI : IntegrableOn (fun u => g u ^ 2) (Set.Icc 0 T) volume :=
    Measure.integrableOn_of_bounded (M := M ^ 2) measure_Icc_lt_top.ne
      (hg.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact abs_sq_le_sq_of_abs_le (hM u))
  have hSqEqIndicator : (fun u => g u ^ 2) = (Set.Icc 0 T).indicator (fun u => g u ^ 2) := by
    funext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_apply, if_pos hu]
    · rw [Set.indicator_apply, if_neg hu, hz u hu]
      ring
  have hG : Integrable (fun u => g u ^ 2) := by
    rw [hSqEqIndicator]
    exact hI.integrable_indicator measurableSet_Icc
  calc ∫ u in (0 : ℝ)..T, g (u - a) ^ 2 = ∫ u in Set.Ioc 0 T, g (u - a) ^ 2 :=
        intervalIntegral.integral_of_le hT
    _ ≤ ∫ u, g (u - a) ^ 2 :=
        setIntegral_le_integral (hG.comp_sub_right a)
          (Filter.Eventually.of_forall fun u => sq_nonneg _)
    _ = ∫ u, g u ^ 2 := integral_sub_right_eq_self (fun u => g u ^ 2) a
    _ = ∫ u in (0 : ℝ)..T, g u ^ 2 := by
        rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
          ← integral_indicator measurableSet_Icc, ← hSqEqIndicator]

theorem shifted_twist_correlation_le {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F)
    (τ σ : G) (a : ℝ) :
    ∫ u in (0 : ℝ)..T, expHalfTwist F τ (u - a) * expHalfTwist F σ u * Real.exp (-u) ≤
      Real.exp (-(a / 2)) / 2 *
        ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) := by
  obtain ⟨hm1, hTauMiddle, hTauZero⟩ := hF τ
  obtain ⟨hMeasSigma, hSigmaMiddle, hz2⟩ := hF σ
  obtain ⟨boundTau, hM1⟩ := exists_abs_le_of_bv_and_support hT hTauMiddle hTauZero
  obtain ⟨M2, hM2⟩ := exists_abs_le_of_bv_and_support hT hSigmaMiddle hz2
  have hMeasShiftTau : Measurable fun u => F τ (u - a) := hm1.comp (measurable_id.sub_const a)
  have hWeightedProductEq : (fun u => expHalfTwist F τ (u - a) * expHalfTwist F σ u * Real.exp (-u)) =
      fun u => Real.exp (-(a / 2)) * (F τ (u - a) * F σ u) := by
    funext u
    have he : Real.exp ((u - a) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(a / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [expHalfTwist]
    calc Real.exp ((u - a) / 2) * F τ (u - a) * (Real.exp (u / 2) * F σ u) * Real.exp (-u)
        = (Real.exp ((u - a) / 2) * Real.exp (u / 2) * Real.exp (-u)) * (F τ (u - a) * F σ u) := by
          ring
      _ = Real.exp (-(a / 2)) * (F τ (u - a) * F σ u) := by rw [he]
  rw [hWeightedProductEq, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun u => F τ (u - a) * F σ u) volume 0 T :=
    intervalIntegrable_of_bounded (g := fun u => F τ (u - a) * F σ u) (hMeasShiftTau.mul hMeasSigma) (boundTau * M2)
      (fun u => by
        show |F τ (u - a) * F σ u| ≤ boundTau * M2
        rw [abs_mul]
        exact mul_le_mul (hM1 _) (hM2 u) (abs_nonneg _) ((abs_nonneg _).trans (hM1 0))) 0 T
  have hs1 : IntervalIntegrable (fun u => F τ (u - a) ^ 2) volume 0 T :=
    intervalIntegrable_of_bounded (hMeasShiftTau.pow_const 2) (boundTau ^ 2) (fun u => abs_sq_le_sq_of_abs_le (hM1 _)) 0 T
  have hSigmaSqIntegrable : IntervalIntegrable (fun u => F σ u ^ 2) volume 0 T :=
    intervalIntegrable_of_bounded (hMeasSigma.pow_const 2) (M2 ^ 2) (fun u => abs_sq_le_sq_of_abs_le (hM2 u)) 0 T
  have hmono : ∫ u in (0 : ℝ)..T, F τ (u - a) * F σ u ≤
      ∫ u in (0 : ℝ)..T, (F τ (u - a) ^ 2 + F σ u ^ 2) / 2 :=
    intervalIntegral.integral_mono_on hT hi1 ((hs1.add hSigmaSqIntegrable).div_const 2)
      (fun u _ => by nlinarith [sq_nonneg (F τ (u - a) - F σ u)])
  have hsplit : ∫ u in (0 : ℝ)..T, (F τ (u - a) ^ 2 + F σ u ^ 2) / 2 =
      ((∫ u in (0 : ℝ)..T, F τ (u - a) ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hs1 hSigmaSqIntegrable]
  have hshift := integral_shift_sq_le hT hm1 hM1 hTauZero a
  calc Real.exp (-(a / 2)) * ∫ u in (0 : ℝ)..T, F τ (u - a) * F σ u
      ≤ Real.exp (-(a / 2)) *
          (((∫ u in (0 : ℝ)..T, F τ (u - a) ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (hmono.trans hsplit.le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(a / 2)) *
          (((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2) := by
        gcongr
    _ = Real.exp (-(a / 2)) / 2 *
          ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) := by ring

theorem geom_sum_Icc_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ j ≤ r / (1 - r) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) h0 h1

end TwistCorrelation

open TwistCorrelation in
theorem exists_explicit_formula_comparison (hFieldResult : ZeroEstimates.isShareSystem sh) (K0 : ℕ) : ∃ C : ℝ,
    ∀ (T δ : ℝ) (F : G → ℝ → ℝ), 0 < T → 0 ≤ δ → IsBoundedVariationSupported T F → (∀ τ u, 0 ≤ F τ u) →
      primeSumFunctional sh 0 T δ (expHalfTwist F) ≤
        primeShiftCorrelation sh K0 T (expHalfTwist F) + C * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
  obtain ⟨hFormulaLeft, hFormulaMiddle, -⟩ := hFieldResult
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun p : ℕ => Real.exp (-(Real.log (p : ℝ) / 2)) := ⟨_, rfl⟩
  have hr0 : ∀ p, 0 ≤ r p := fun p => by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : ∀ p : ℕ, p.Prime → r p < 1 := fun p hp => by
    rw [hr]
    exact Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (half_pos (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt))))
  have hLogRatioNonneg : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p * (r p / (1 - r p)) := fun p hp =>
    mul_nonneg (Real.log_natCast_nonneg p) (div_nonneg (hr0 p) (by linarith [hr1 p hp]))
  refine ⟨∑ p ∈ Finset.range (K0 + 1) with p.Prime, Real.log p * (r p / (1 - r p)), ?_⟩
  intro T δ F hT hδ hF hpos
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hT.le fun u _ => sq_nonneg _
  have hI0 : ∀ (a : ℝ) (τ σ : G),
      0 ≤ ∫ u in (0 : ℝ)..T, expHalfTwist F τ (u - a) * expHalfTwist F σ u * Real.exp (-u) :=
    fun a τ σ => intervalIntegral.integral_nonneg hT.le fun u _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos _ _))
        (mul_nonneg (Real.exp_pos _).le (hpos _ _))) (Real.exp_pos _).le
  have hWeightedSumNonneg : ∀ (p j : ℕ), 0 ≤ ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u) :=
    fun p j => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hFormulaLeft c p) (Finset.sum_nonneg fun τ _ => hI0 _ _ _)
  have hWeightedSumBound : ∀ (p j : ℕ), ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u) ≤
        Real.exp (-((j * Real.log p) / 2)) * S := by
    intro p j
    have hc : ∀ c : G, ∑ τ : G, ∫ u in (0 : ℝ)..T,
        expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u) ≤
          Real.exp (-((j * Real.log p) / 2)) * S := by
      intro c
      have hTranslatedSumEqS : ∑ τ : G, ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2 = S := by
        rw [hS]
        exact Fintype.sum_equiv (Equiv.mulLeft (c ^ j)) _ _ (fun τ => rfl)
      calc ∑ τ : G, ∫ u in (0 : ℝ)..T,
            expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u)
          ≤ ∑ τ : G, Real.exp (-((j * Real.log p) / 2)) / 2 *
              ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2) :=
            Finset.sum_le_sum fun τ _ => shifted_twist_correlation_le hT.le hF τ (c ^ j * τ) _
        _ = Real.exp (-((j * Real.log p) / 2)) / 2 *
              ((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
                ∑ τ : G, ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = Real.exp (-((j * Real.log p) / 2)) * S := by
            rw [hTranslatedSumEqS, ← hS]
            ring
    calc ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
          expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u)
        ≤ ∑ c : G, sh c p * (Real.exp (-((j * Real.log p) / 2)) * S) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc c) (hFormulaLeft c p)
      _ = (∑ c : G, sh c p) * (Real.exp (-((j * Real.log p) / 2)) * S) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (-((j * Real.log p) / 2)) * S :=
          mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hS0) (hFormulaMiddle p)
  have hLogMulExpLe : ∀ (p j : ℕ),
      Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) ≤ Real.log p := fun p j =>
    mul_le_of_le_one_right (Real.log_natCast_nonneg p) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg j))
        (Real.log_natCast_nonneg p))))
  have hPrimePartialSumBound : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N,
      Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T,
          expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u) ≤
        Real.log p * (r p / (1 - r p)) * S := by
    intro p hp N
    have hExpEqRPow : ∀ j : ℕ, Real.exp (-((j * Real.log p) / 2)) = r p ^ j := fun j => by
      rw [hr]
      dsimp only
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc ∑ j ∈ Finset.Icc 1 N,
          Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
            ∫ u in (0 : ℝ)..T,
              expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u)
        ≤ ∑ j ∈ Finset.Icc 1 N, Real.log p * (Real.exp (-((j * Real.log p) / 2)) * S) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (hLogMulExpLe p j) (hWeightedSumBound p j) (hWeightedSumNonneg p j) (Real.log_natCast_nonneg p)
      _ = Real.log p * S * ∑ j ∈ Finset.Icc 1 N, r p ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hExpEqRPow j]; ring
      _ ≤ Real.log p * S * (r p / (1 - r p)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Icc_le (hr0 p) (hr1 p hp) N)
            (mul_nonneg (Real.log_natCast_nonneg p) hS0)
      _ = Real.log p * (r p / (1 - r p)) * S := by ring
  unfold primeSumFunctional primeShiftCorrelation
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => K0 < p)]
  have hPrimeFilterEq : ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
      (fun p => K0 < p) = (Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ K0 < p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h2.pos⟩, h3⟩
  rw [hPrimeFilterEq]
  apply add_le_add
  · refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (hLogMulExpLe p j) (hWeightedSumNonneg p j)
  · rw [Finset.sum_mul]
    have hsub : ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
        (fun p => ¬K0 < p) ⊆ (Finset.range (K0 + 1)).filter (fun p => p.Prime) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.1.2.1⟩
    calc _ ≤ ∑ p ∈ ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
            (fun p => ¬K0 < p), Real.log p * (r p / (1 - r p)) * S :=
          Finset.sum_le_sum fun p hp => hPrimePartialSumBound p
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1 _
      _ ≤ ∑ p ∈ (Finset.range (K0 + 1)).filter (fun p => p.Prime),
            Real.log p * (r p / (1 - r p)) * S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            mul_nonneg (hLogRatioNonneg p (Finset.mem_filter.mp hp).2) hS0

end ZetaTheory
