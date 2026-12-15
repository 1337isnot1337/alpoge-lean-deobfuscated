/- Reading edition
Shows that, for suitably large exponent c, a measurable profile supported on [1, 2l] can
be replaced by its k-reduced version while preserving the estimate, with explicit
logarithmic and error-term corrections.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.R.ReducedProfileSplitApproximation
public import P.AuxiliaryBounds.I.IntegerReductionRenamingInvariance
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.D.DecodingStepWithLogarithmicGrowthLoss
public import P.AuxiliaryBounds.I.IntegerWeightedApproxDrop
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.N.NondegenerateIndexingBounds
public import P.ZeroEstimates.P.PowerAndLogarithmBounds
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

set_option maxHeartbeats 800000 in
theorem exists_reduced_profile_estimate : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => f μ / l.toNNReal) (fun _ => q₀) B e →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => reduceProfile k f μ / l.toNNReal) (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c)
      (e + 10 / S) := by
  obtain ⟨boundW, hW⟩ := exists_reduced_profile_split_approx
  refine ⟨boundW + 1, ?_⟩
  intro w ω S G L l B e k b q q₀ _ _ f hreg hL2 hLc hSBound hGBound hSPowLeL hBBound hfm hfl hfμ hfBound hPl hkBound hkLe hbBound hqBound
    hbq hLogQBound hB he hq₀ hRatApprox3 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => reduceProfile k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - reduceProfile k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1
  have hSNonempty : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeL : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hSPowLeL
  have hSevenLePZero : (7 : ℝ) ≤ P₀ := by
    have h1 := hPl P₀ hP₀
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    linarith
  have hb2 : 2 ≤ b := by
    have h1 := hbBound P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have hOneLeQ : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have hbAndQDivSqrt : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := hbAndQDivSqrt.2; omega⟩
  have hLLeS : L ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero boundW)) hLc
  have hSevenLePrimes : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have hMeasAZero : Measurable a₀ := hfm.div_const _
  have hAZeroLeOne : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set evalL : SampleDomain → ZMod q := L' ()
  have hEvalLNondeg : Uniform2 evalL := nondegenerate_comp_equiv hL' (Equiv.funUnique Unit (ZMod q))
  obtain ⟨X, Y, hXY, hm⟩ := exists_modular_pair_for_shears (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) hbAndQDivSqrt.1 hbq hq₀ rfl hEvalLNondeg
  have hXNondeg : Uniform2 fun o (_ : Unit) => X o := nondegenerate_comp_equiv (nondegenerate_fst_of_pair hXY) (Equiv.funUnique Unit (ZMod q₀)).symm
  have hApplyX := hRatApprox3 (fun _ => X) hXNondeg
  obtain ⟨y, f₀, hy, hf₀, hFBound12, hFSum2⟩ : ∃ (y : w.A.M.F) (f₀ : Nat.Primes → ℝ), IsRat w.d y (100 * L ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), IsApproximateReduction (tau2 S) E (lift2 X) →
        dist (w.A.restrictValue P y) (w.digitCone P a₀ (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have hAZeroCond : HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₀) := by
      refine ⟨fun P _ => ⟨fun _ => isDecreasingProfile_singleLayer hMeasAZero ⟨1, hAZeroLeOne⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [singleLayerProfile, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast hAZeroLeOne μ
          linarith
        · simp only [singleLayerProfile, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := hGBound P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have hqZeroCond : SizeParams ω S 1 (fun (_ : Unit) => q₀) := by
      have hbLeQZero : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have hqZeroLeQSq : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have hqZeroPos : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log hqZeroPos (by exact_mod_cast hqZeroLeQSq)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h2 := PowerAndLogBounds.twice_fourth_root_le_self         (S := S) (by linarith)
        linarith
      · have h1 := hbBound P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast hbLeQZero
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have hLimitData := shift_chain_of_integer_lifts (by linarith) hAZeroCond hqZeroCond hXNondeg
    have hTruncated := Setup2.HasWeightedApprox.truncate2 hreg hLimitData (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) hApplyX (ν := Real.sqrt L)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [Setup2.multiSum_unit]
        have hENondeg : Uniform2 (E ()) := nondegenerate_comp_equiv hE (Equiv.funUnique Unit _)
        rw [w.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAZero ⟨1, hAZeroLeOne⟩ hENondeg]
        exact le_trans (w.norm_weightedSupport_le_sqrt_log P hMeasAZero hAZeroLeOne (DigitPartitionGeometry.nondegenerate_slot_pair hENondeg Nat.one_pos))
          (Real.sqrt_le_sqrt (hGBound P hP)))
    obtain ⟨y, f₀, hy, hf₀, hFBound12, hFSum2⟩ := hTruncated.mono (PowerAndLogBounds.sqrt_log_bound_le hS hL2 hSBound) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, hFBound12, fun P hP E hE => ?_⟩
    have h := hFSum2 P hP (fun _ => E) (bounds_unit hE)
    rw [Setup2.multiSum_unit] at h
    dsimp only at h
    rwa [w.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAZero ⟨1, hAZeroLeOne⟩ hE.1] at h
  have hExistsPairNondeg : ∀ P ∈ ω.S, ∃ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) ∧
      Indep E₀ (pair2 (lift2 evalL) E) ∧ IsApproximateReduction (tau2 S) E (lift2 evalL) ∧ IsApproximateReduction (tau2 S) E₀ (lift2 Y) ∧
      ∀ v : ℕ, v < k → IsApproximateReduction (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPb := hbBound P hP
    have hOneLeSPow : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb
    have hkLeP : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : L ^ 2 ≤ l ^ 2 := by
        have : L ≤ l := le_trans hLLeS (le_trans (le_self_pow₀ (by linarith) (by norm_num)) hSPowLeL)
        gcongr
      nlinarith [hkLe, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hbPos : (0 : ℝ) < b := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hP0) (by positivity : (0:ℝ) < S ^ 21)]
    have hm1 : ((P : ℕ) ^ 1 : ℕ) = (P : ℕ) := pow_one _
    have hBoundZero := PowerAndLogBounds.ratio_le_inv_pow_twenty (S := S) (k := 0) (by linarith) hP0 hPb (by linarith) le_rfl
    have hBoundK := PowerAndLogBounds.ratio_le_inv_pow_twenty (S := S) (by linarith) hP0 hPb hkLeP (Nat.cast_nonneg k)
    refine ⟨E, E₀, h1, h2, ⟨nondegenerate_fst_of_pair h1, ?_⟩, ⟨nondegenerate_snd_of_pair h1, ?_⟩, fun v hv => ⟨?_, ?_⟩⟩
    · refine le_trans h3 (le_trans ?_ hBoundZero)
      push_cast [hm1]
      rw [div_le_div_iff₀ (by positivity) hbPos]
      nlinarith
    · refine le_trans h4 (le_trans ?_ hBoundZero)
      push_cast [hm1]
      rw [div_le_div_iff_of_pos_right hbPos]
      nlinarith
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact nondegenerate_fst_of_pair (nondegenerate_comp_equiv h1 e)
    · refine le_trans (h5 v hv.le) (le_trans ?_ hBoundK)
      push_cast [hm1]
      exact le_rfl
  obtain ⟨u, g, hu, hg, hug, hgm⟩ := hW w ω S G L l B (e + 1 / S) (100 * L ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y y f₀
    hreg hL2 (PowerAndLogBounds.pow_le_of_succ_pow_le (by linarith) hLc) hSBound hGBound hSPowLeL hBBound hfm hfl hfμ hfBound hPl hkBound hkLe
    (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q)) hLogQBound)
    hB (by have := PowerAndLogBounds.one_div_le_rpow_neg_half (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ hFBound12 hFSum2 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := hExistsPairNondeg P hP
      exact ⟨E, E₀, h1, h5⟩)
  have hLocLift : Loc (lift2 evalL) := by
    obtain ⟨I, hI⟩ := hEvalLNondeg.1
    exact ⟨I, fun ω ω' h => by simp only [lift2, hI h]⟩
  have hLocLiftY : Loc (lift2 Y) := by
    obtain ⟨I, hI⟩ := (nondegenerate_snd_of_pair hXY).1
    exact ⟨I, fun ω ω' h => by simp only [lift2, hI h]⟩
  have hAdjFLeF : ∀ μ, reduceProfile k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have hMeasAdjF : Measurable (reduceProfile k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have hMeasAOne : Measurable a₁ := hMeasAdjF.div_const _
  have hMeasATwo : Measurable a₂ := (hfm.sub hMeasAdjF).div_const _
  have hAOneLeOne : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (hAdjFLeF μ) bot_le) (hAZeroLeOne μ)
  have hATwoLeOne : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (hAZeroLeOne μ)
  choose firstLift secondLift hp1 hp2 hp3 hCompat31 hDistBound22 using hExistsPairNondeg
  set liftPair : Unit ⊕ Unit → SampleDomain → ℤ := Sum.elim (fun _ => lift2 evalL) (fun _ => lift2 Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → SampleDomain → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => firstLift P hP) (fun _ => secondLift P hP) else fun _ _ => 0 with hSmall24
  have hShiftChainPair : ShiftChainCondition ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) P)) liftPair := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocLift
      | inr _ => exact hLocLiftY
    · simp; linarith
    · cases α with
      | inl _ => exact isDecreasingProfile_singleLayer hMeasAOne ⟨1, hAOneLeOne⟩
      | inr _ => exact isDecreasingProfile_singleLayer hMeasATwo ⟨1, hATwoLeOne⟩
    · have h1 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (singleLayerProfile γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
        by_cases hm0 : m = 0
        · simp only [singleLayerProfile, hm0, if_true]
          have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
          linarith
        · simp only [singleLayerProfile, hm0, if_false]
          simp; linarith
      cases α with
      | inl _ => exact h1 a₁ hAOneLeOne m μ
      | inr _ => exact h1 a₂ hATwoLeOne m μ
    · have := hGBound P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => firstLift P hP) (fun _ => secondLift P hP), bounds_pair (hp3 P hP) (hCompat31 P hP) (hp1 P hP)⟩
  have hShiftChainLeft : ShiftChainCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) (fun _ => lift2 evalL) := by
    refine ⟨fun _ => hLocLift, ?_, fun P hP => ⟨fun _ => isDecreasingProfile_singleLayer hMeasAOne ⟨1, hAOneLeOne⟩, fun _ m μ => ?_, ?_,
      ⟨fun _ => firstLift P hP, bounds_unit (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · by_cases hm0 : m = 0
      · simp only [singleLayerProfile, hm0, if_true]
        have : (a₁ μ : ℝ) ≤ 1 := by exact_mod_cast hAOneLeOne μ
        linarith
      · simp only [singleLayerProfile, hm0, if_false]
        simp; linarith
    · have := hGBound P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have hTauNonneg2 : 0 ≤ tau2 S := by unfold tau2; positivity
  have hSmall24 : ∀ P ∈ ω.S, Bounds5 (4 * tau2 S) (E2 P) liftPair := by
    intro P hP
    have h := bounds_pair (hp3 P hP) (hCompat31 P hP) (hp1 P hP)
    show Bounds5 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => firstLift P hP) (fun _ => secondLift P hP) else fun _ _ => 0) liftPair
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have hDistReduceBound : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.A.restrictValue P u)
      (w.coneSum2 P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (firstLift P hP) (secondLift P hP) (hp1 P hP) (hDistBound22 P hP)
    show dist _ (w.coneSum2 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => firstLift P hP) (fun _ => secondLift P hP) else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, Setup2.multiSum_sum_unit_unit]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAOne ⟨1, hAOneLeOne⟩ (nondegenerate_fst_of_pair (hp1 P hP)),
      w.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasATwo ⟨1, hATwoLeOne⟩ (nondegenerate_snd_of_pair (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hInvSLeTenth : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hSevenDivSLeTenth : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hOneLeQ2 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg hOneLeQ2
  have hLogQLeSRpow : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) hLogQBound
  have hSAuxBound := PowerAndLogBounds.twice_fourth_root_le_self (S := S) (by linarith)
  have hLPowLeS : L ^ boundW ≤ S := PowerAndLogBounds.pow_le_of_succ_pow_le (by linarith) hLc
  have hOneLeLPow : 1 ≤ L ^ boundW := one_le_pow₀ (by linarith)
  have hSLeL : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hSPowLeL
  have hIntFNonneg : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have hIntAdjFLe : ∫ μ, (reduceProfile k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (reduceProfile k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast hAdjFLeF μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (hfBound μ h0)
        have h3 := hAdjFLeF μ
        rw [h0] at h3
        have h2 : reduceProfile k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (reduceProfile k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (reduceProfile k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have hIntDiffLe : 2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left hIntDiffLe hLogQNonneg
    have h2 := mul_le_mul_of_nonneg_right hLogQLeSRpow (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left hSAuxBound (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have hTotalBoundLeG : B + Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ boundW ≤ 4 * G := by
    have h2 : l * L ^ boundW ≤ l * S := mul_le_mul_of_nonneg_left hLPowLeS (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left hSLeL (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      Bounds5 (tau2 S) (Sum.elim E E') (Sum.elim (fun _ => lift2 evalL) (fun _ => lift2 Y)) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (_ : Unit) => lift2 evalL o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => firstLift P hP, fun _ => secondLift P hP, bounds_pair (hp3 P hP) (hCompat31 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : lift2 evalL o = lift2 evalL o' := congrArg Prod.fst h
      have h2 : firstLift P hP o = firstLift P hP o' := congrArg Prod.snd h
      simp only [pair2, h1, h2]
  have hMerged := w.rational_approx_of_local_closeness hreg hShiftChainPair hu le_rfl E2 hSmall24 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) hDistReduceBound
  have hDropped := Setup2.HasWeightedApprox.drop (a := fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) (V := fun _ => lift2 evalL) (V' := fun _ => lift2 Y)
    hreg hShiftChainPair hShiftChainLeft hind hTotalBoundLeG (by linarith) hMerged
  have hV : (fun α => lift2 (L' α)) = fun (_ : Unit) => lift2 evalL := by
    funext α
    rfl
  rw [hV]
  refine hDropped.mono ?_ ?_
  · have hSPowThirtyLeL : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) hSPowLeL
    have hA : l ≤ l * L ^ boundW := le_mul_of_one_le_right (by linarith) hOneLeLPow
    have hMulLTwoLe := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * L ^ boundW)
    rw [pow_succ L boundW]
    have hMulAssoc : l * (L ^ boundW * L) = l * L ^ boundW * L := by ring
    rw [hMulAssoc]
    linarith
  · exact le_of_eq (by ring)

end ZeroEstimates
