/- Reading edition
Proves exponential band criteria: a₀ * Real.exp (-x) lies in the stated Set.Ioc band
exactly when (M - t - 1) * η ≤ x < (M - t) * η, and, for a₀, η, μ > 0, μ lies in the
corresponding band exactly when ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1
(mem_band_iff_floor_eq). It proves stepFiber is nonnegative. It also proves
exists_scale_grid_for_profiles: there are thresholds c₀ and x₀ such that, when
c₀ ≤ bound5 and x₀ ≤ Support2.x, every component bi has an ExtendedGridPoint g with Support2.a₀ / R.q₀ ^ 3 ≤ g.β ≤
Support2.a₀ / R.q₀, (g.K : ℝ) ≤ Support2.x ^ (a + 12), Real.exp (g.K * g.η) ≤ 2, and
GaloisWeightFamily.On2 compatibility with indicatorProfile2.
Warning: uniformization_nonneg proves 0 ≤ Support2.stepFiber b τ u; no uniformization
object appears in its statement.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.N.NormalizedModelIdentities

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit.ExponentialBands

theorem mul_exp_neg_lt_iff {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem mul_exp_neg_le_mul_exp_neg_iff {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem mul_exp_neg_mem_ioc_iff {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, mul_exp_neg_lt_iff ha, mul_exp_neg_le_mul_exp_neg_iff ha]
  exact and_comm

theorem mem_band_iff_floor_eq {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have hExpNegLogRatio : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := mul_exp_neg_mem_ioc_iff (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [hExpNegLogRatio] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem uniformization_nonneg {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (Support2 : ZeroDensityData L β₀ A a c B) (b : Fin Support2.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ Support2.stepFiber b τ u := by
  unfold ZeroDensityData.stepFiber bucketWeight
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold shiftedStepFunction
  split_ifs <;> positivity

theorem exists_scale_grid_for_profiles :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ bi : Fin Support2.I × Fin R.componentInterval, ∃ g : ExtendedGridPoint, Support2.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ Support2.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ Support2.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      GaloisWeightFamily.On2 g Support2.sc.n (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 hc0LeBound5 windowProfileFamily upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ bound5 hc0LeBound5 windowProfileFamily upperExponent c B
  refine ⟨max x₁ 8, fun Support2 R hx bi => ?_⟩
  have hEightLeX : (8 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, hComponentGridSpec, -⟩ := hx₁ Support2 R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  have hT : (100 : ℝ) ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hh : 0 < Support2.h := lt_of_lt_of_le (by positivity) Support2.hSieve2.hPowLeH
  have ha₀ : 0 < Support2.a₀ := by unfold ZeroDensityData.a₀; positivity
  have hEtaPos : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
  have hStepPos : 0 < R.agreeOn := by unfold RefinedSetup.agreeOn; positivity
  have hEtaLeFiftieth : R.agreeOn ≤ 1 / 50 := by
    unfold RefinedSetup.agreeOn
    exact (div_le_self hEtaPos.le hM).trans Support2.etaLe
  have hStepLeTenth : R.agreeOn ≤ 1 / 10 := by linarith
  obtain ⟨hWidthPos, hWidthBound⟩ := blockLength_pos_and_le hStepPos hStepLeTenth
  have hWidthCastPos : (0 : ℝ) < blockLength R.agreeOn := by exact_mod_cast hWidthPos
  have hXLeQZero : Support2.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.ha0_2
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.hqZeroLower
  have hQZeroPos : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.logBaseModulus := by
    unfold RefinedSetup.logBaseModulus
    have hLogEightLeLogQZero : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have hLogEightEq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hLogTwoUpper := Real.log_two_lt_d9
  have hIndexSuccLeCount : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.componentInterval := by exact_mod_cast bi.2.isLt
  have hpc : (R.componentInterval : ℝ) * (R.agreeOn * blockLength R.agreeOn) ≤ R.logBaseModulus + 2 * Real.log 2 := by
    have hm : 0 < R.agreeOn * blockLength R.agreeOn := mul_pos hStepPos hWidthCastPos
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.logBaseModulus) hm.le)
    have hIntervalCast : (R.componentInterval : ℝ) = ⌈R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn)⌉₊ + 1 := by
      unfold RefinedSetup.componentInterval blockCount2
      push_cast
      ring
    rw [hIntervalCast]
    have h1 : ((⌈R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn)⌉₊ : ℝ) + 1) * (R.agreeOn * blockLength R.agreeOn) ≤
        (R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn) + 2) * (R.agreeOn * blockLength R.agreeOn) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.logBaseModulus / (R.agreeOn * blockLength R.agreeOn)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, hMDef⟩ : ∃ M : ℤ, M = ⌈R.logBaseModulus / R.agreeOn⌉ + ((bi.2 : ℕ) + 1) * (blockLength R.agreeOn : ℤ) := ⟨_, rfl⟩
  have hLLeCeilMulStep : R.logBaseModulus ≤ (⌈R.logBaseModulus / R.agreeOn⌉ : ℝ) * R.agreeOn := (div_le_iff₀ hStepPos).mp (Int.le_ceil _)
  have hCeilMulStepLt : (⌈R.logBaseModulus / R.agreeOn⌉ : ℝ) * R.agreeOn < R.logBaseModulus + R.agreeOn := by
    have := Int.ceil_lt_add_one (R.logBaseModulus / R.agreeOn)
    have h := mul_lt_mul_of_pos_right this hStepPos
    rwa [add_mul, div_mul_cancel₀ _ hStepPos.ne', one_mul] at h
  have hMMulStepEq : (M : ℝ) * R.agreeOn =
      (⌈R.logBaseModulus / R.agreeOn⌉ : ℝ) * R.agreeOn + (((bi.2 : ℕ) : ℝ) + 1) * (R.agreeOn * blockLength R.agreeOn) := by
    rw [hMDef]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.agreeOn * blockLength R.agreeOn) ≤ R.componentInterval * (R.agreeOn * blockLength R.agreeOn) :=
    mul_le_mul_of_nonneg_right hIndexSuccLeCount (mul_pos hStepPos hWidthCastPos).le
  have hOffsetNonneg : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.agreeOn * blockLength R.agreeOn) := by positivity
  have hLLeMMulStep : R.logBaseModulus ≤ (M : ℝ) * R.agreeOn := by linarith
  have hMMulStepLeThreeL : (M : ℝ) * R.agreeOn ≤ 3 * R.logBaseModulus := by linarith
  have hScaledExpPos : 0 < Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn)), R.agreeOn, blockLength R.agreeOn, hScaledExpPos, hStepPos, hEtaLeFiftieth⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.logBaseModulus) := by
      unfold RefinedSetup.logBaseModulus
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log hQZeroPos]
    show Support2.a₀ / (R.q₀ : ℝ) ^ 3 ≤ Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, mul_exp_neg_le_mul_exp_neg_iff ha₀]
    exact hMMulStepLeThreeL
  ·
    have hQZeroEqExpL : (R.q₀ : ℝ) = Real.exp R.logBaseModulus := by unfold RefinedSetup.logBaseModulus; rw [Real.exp_log hQZeroPos]
    show Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn)) ≤ Support2.a₀ / R.q₀
    rw [hQZeroEqExpL, div_eq_mul_inv, ← Real.exp_neg, mul_exp_neg_le_mul_exp_neg_iff ha₀]
    exact hLLeMMulStep
  ·
    show (blockLength R.agreeOn : ℝ) ≤ Support2.x ^ (a + 12)
    have hWidthLeLogTwoDivStep : (blockLength R.agreeOn : ℝ) ≤ Real.log 2 / R.agreeOn :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) hStepPos.le)
    have hLogTwoDivStepLeInv : Real.log 2 / R.agreeOn ≤ 1 / R.agreeOn := div_le_div_of_nonneg_right (by linarith) hStepPos.le
    have hxa : (Support2.x ^ (a + 7))⁻¹ ≤ R.agreeOn := by
      have h1 : Support2.x ^ (-a) * Support2.x ^ (-7 : ℝ) ≤ Support2.η * Support2.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right Support2.hEtaLower4 (by positivity)
      have h2 : Support2.x ^ (-a) * Support2.x ^ (-7 : ℝ) = (Support2.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.hEtaDivLower
      unfold RefinedSetup.agreeOn
      linarith
    have hinv : 1 / R.agreeOn ≤ Support2.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) hStepPos).mp hxa
    have hmono : Support2.x ^ (a + 7) ≤ Support2.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((blockLength R.agreeOn : ℝ) * R.agreeOn) ≤ 2
    calc Real.exp ((blockLength R.agreeOn : ℝ) * R.agreeOn) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have hSLeN : ∀ τ u, R.S (.inr bi) τ u ≤ Support2.sc.n := by
      intro τ u
      show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u ≤ Support2.sc.n
      unfold complementBlock
      split_ifs
      · exact complement_le (fun τ u => uniformization_nonneg Support2 bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, hGSpec⟩ := hComponentGridSpec (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := hGSpec τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show levelIndicator2 Support2.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold levelIndicator2
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := hSLeN τ (Real.log (Support2.a₀ / μ))
      have h2 : (Support2.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have hMuPos : 0 < μ := lt_trans (mul_pos hScaledExpPos (Real.exp_pos _)) hμ.1
      have hMuPrimePos : 0 < μ' := lt_trans (mul_pos hScaledExpPos (Real.exp_pos _)) hμ'.1
      have hc := (mem_band_iff_floor_eq ha₀ hStepPos hMuPos M t).mp hμ
      have hc' := (mem_band_iff_floor_eq ha₀ hStepPos hMuPrimePos M t).mp hμ'
      have hBlockEstimate := block_isStep (L := R.logBaseModulus) (n := Support2.sc.n) (F := Support2.stepFiber bi.1) hStepPos (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (Support2.a₀ / μ)) = R.S (.inr bi) τ (Real.log (Support2.a₀ / μ')) := by
        show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ (Real.log (Support2.a₀ / μ)) =
          complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ (Real.log (Support2.a₀ / μ'))
        rw [hBlockEstimate (Real.log (Support2.a₀ / μ)), hBlockEstimate (Real.log (Support2.a₀ / μ')), hc, hc']
      show levelIndicator2 Support2.a₀ (R.S (.inr bi) τ) d μ = levelIndicator2 Support2.a₀ (R.S (.inr bi) τ) d μ'
      unfold levelIndicator2
      rw [e1]
      simp only [hMuPos, hMuPrimePos, true_and]
    ·
      show levelIndicator2 Support2.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold levelIndicator2
      rw [ite_eq_right_iff]
      rintro ⟨hMuPos, hlt⟩
      exfalso
      have hSAtLogNeZero : R.S (.inr bi) τ (Real.log (Support2.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have hBlockStartLe : ((⌈R.logBaseModulus / R.agreeOn⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * blockLength R.agreeOn) * R.agreeOn ≤
            Real.log (Support2.a₀ / μ) ∧
          Real.log (Support2.a₀ / μ) < ((⌈R.logBaseModulus / R.agreeOn⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * blockLength R.agreeOn) * R.agreeOn := by
        by_contra hcon
        apply hSAtLogNeZero
        apply block_eq_zero_outside hStepPos hStepLeTenth
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (Support2.a₀ / μ) / R.agreeOn⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.logBaseModulus / R.agreeOn⌉ + ((bi.2 : ℕ) : ℤ) * (blockLength R.agreeOn : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ hStepPos]
        push_cast
        exact hBlockStartLe.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ hStepPos, hMDef]
        push_cast
        exact hBlockStartLe.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hTLtWidth : t < blockLength R.agreeOn := by
        have : (t : ℤ) < (blockLength R.agreeOn : ℤ) := by rw [ht, hMDef]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn)) * Real.exp (t * R.agreeOn))
          (Support2.a₀ * Real.exp (-((M : ℝ) * R.agreeOn)) * Real.exp ((t + 1) * R.agreeOn)) := by
        rw [mem_band_iff_floor_eq ha₀ hStepPos hMuPos M t, ← hN]
        omega
      exact hoff t hTLtWidth hmem
    ·
      intro k μ
      show levelIndicator2 Support2.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold levelIndicator2
      split_ifs <;> simp

end OutputSplit.ExponentialBands

end ZetaTheory
