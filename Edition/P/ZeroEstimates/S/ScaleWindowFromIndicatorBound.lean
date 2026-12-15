/- Reading edition
Deduces a polynomial scale-window estimate from the interval indicator bound hypothesis,
using the exponential polynomial built from the dyadic parameter factor.
-/

module
public import P.ZeroEstimates.U.UniformGluedIntervalProfileCondition
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.S.SingletonRationalApproximantConstruction
public import P.ZeroEstimates.P.PlainLimitApproximationBasics
public import P.ZeroEstimates.A.ApproximationStabilityUnderWeightChanges
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.R.RationalApproximantFamilyStability
public import P.ZeroEstimates.P.PolynomialScaleWindowEstimates
public import P.ZeroEstimates.G.GluedIndicatorWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem scaleWindowBound_of_indicatorBound (h : IntervalProfileApproximation) : IntervalApproximantExists := by
  obtain ⟨witness, hW⟩ := h
  refine ⟨PolynomialScaleWindow.to_exp_poly witness, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ hNScale hjn hLamBound hlo hlh hhi hwi hProd hLogY hΛ hYPowMulLe hQLeT
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (witness + 1) := ⟨_, rfl⟩
  have hSNonempty : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.weightSum3
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hc0 : PolynomialScaleWindow.to_exp_poly witness ≠ 0 := by have := PolynomialScaleWindow.one_le_scale_exponent witness; omega
  have hTLeLam : T ≤ lam := (le_self_pow₀ hOneLeT hc0).trans hLamBound
  have hOneLeLam : (1 : ℝ) ≤ lam := by linarith
  have hLamLeLamPow : lam ≤ lam ^ PolynomialScaleWindow.to_exp_poly witness := le_self_pow₀ hOneLeLam hc0
  have hOneLeLamPow : (1 : ℝ) ≤ lam ^ PolynomialScaleWindow.to_exp_poly witness := one_le_pow₀ hOneLeLam
  have hPrimeLower := (hwi P₀ hP₀).1
  have hPrimeUpper := (hwi P₀ hP₀).2
  have hYPos : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.primeGe P₀ hP₀
    linarith
  have hYLeExpT : Y ≤ Real.exp T := by
    rw [← Real.exp_log hYPos]; exact Real.exp_le_exp.2 hLogY
  have hD : PolynomialScaleWindow.Data2 witness T lam lo hi S := ⟨hT, hLamBound, hlo, hlh, hhi, by linarith, hS⟩
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLogQLeT : Real.log q ≤ T := (Real.log_le_iff_le_exp hQPos).2 hQLeT
  have hYPowNonneg : 0 ≤ Y ^ n := pow_nonneg hYPos.le n
  have hPrimePowLeYPow : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have hNLogPrimeLeT : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have hPrimePos : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos hPrimePos n) ?_) hLogQLeT
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := hPrimePowLeYPow P hP
      _ ≤ Y ^ n * lam ^ PolynomialScaleWindow.to_exp_poly witness := le_mul_of_one_le_right hYPowNonneg hOneLeLamPow
      _ ≤ q := hYPowMulLe
  have hS0 : 0 < S := by linarith [hD.one_le_S]
  have hreg : GrowthScale ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.hundred_mul_T_sq_le_S], hD.S_pow_fifty_le_hi_S_pow_fifty, hD.log_hi_S_pow_fifty_le_S, hD.hi_S_pow_fifty_pow_thousand_le.trans hΛ⟩
  have hst : HasUniformProfileBounds ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => glue_isBounded hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.one_le_S,
      fun P hP => (hNLogPrimeLeT P hP).trans hD.T_le_S⟩
    have h1 : ((glue2 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast glue_le_one j _ m μ
    linarith [hD.one_le_S]
  have hSizeParams : SizeParams ω S n (fun _ : Unit => q) := fun _ => ⟨hLogQLeT.trans hD.T_le_S, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ PolynomialScaleWindow.to_exp_poly witness := mul_le_mul (hPrimePowLeYPow P hP) hD.four_mul_S_pow_twenty_le_lam_pow (by positivity) hYPowNonneg
      _ ≤ q := hYPowMulLe⟩
  have hOneLeHundredTSq : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hHasPoint : w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ witness) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => glue2 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact glue_zero _
      rw [hz]
      intro X _
      exact (w.approx_zero_weights ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.one_le_hi]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ PolynomialScaleWindow.to_exp_poly witness)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ hOneLeT)
      have hYZeroNonneg : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have hYZeroLtPZero : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hProd P₀ hP₀).1
      have hYZeroLeY : (Y₀ : ℝ) ≤ Y := by linarith
      have hLamPowLeTwoYZero : lam ^ PolynomialScaleWindow.to_exp_poly witness ≤ 2 * Y₀ := by
        nlinarith [(hProd P₀ hP₀).2, mul_le_of_le_one_right hYZeroNonneg hinv]
      have hYZeroPrimeCondition : ω.InDyadicRange Y₀ (S ^ witness)⁻¹ := fun P hP =>
        ⟨(hProd P hP).1, (hProd P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.inv_T_pow_scale_le_inv_S_pow_c]) hYZeroNonneg)⟩
      have hNLogTwoYZeroBound : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) hYPos.ne'] at e
          linarith [Real.log_two_lt_d9]
        have hLogTwiceYBaseNonneg : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul hNScale hl hLogTwiceYBaseNonneg (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have hHiSPowLeYZero : (hi * S) ^ witness ≤ Y₀ := by linarith [hD.two_mul_hi_S_pow_c_le_lam_pow]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ witness ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ hYZeroNonneg hYZeroLeY n) hD.hi_S_pow_c_le_lam_pow
          (pow_nonneg (by linarith [hD.one_le_hi_mul_S]) _) hYPowNonneg).trans hYPowMulLe
      have hQLeExpHundredTSq : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := hQLeT.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.scale_base_pow_c_le_S hYZeroPrimeCondition hNLogTwoYZeroBound
        hj hjn hD.one_le_lo hD.dyadic_window_pow_le_lo hlh hHiSPowLeYZero (hD.hi_S_pow_c_le_lam_pow.trans hΛ) hq' hQLeExpHundredTSq
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos hOneLeHundredTSq
  have hExit := Setup2.Has2.exit hreg hst hSizeParams hD.hi_mul_base_pow_c_le_hi_S_pow_fifty (by positivity) he1 hHasPoint
  have hExistsPrimeLift : ∀ X : SampleDomain → ZMod q, Uniform2 X → ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction (tau2 S) E (lift2 X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (hSizeParams ()).2 P hP
    have hSTwentyPos : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have hPrimePowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold tau2
    rw [inv_pow, div_le_iff₀ hQPos]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ hSTwentyPos.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hPrimePowNonneg hSTwentyPos.le]) (inv_nonneg.2 hSTwentyPos.le)
  obtain ⟨ζ⟩ := Setup2.RationalApproximantFamily.nonempty_of_increase_tolerance (glue_isBounded hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => glue_le_one j _ i μ) (S := T) hNLogPrimeLeT hD.tau_S_le_inv_T_pow_four hD.inv_T_pow_four_le_quarter hExistsPrimeLift hExit
  have hDataCondition := hD.graded_piece_map_le
  have hDScale := hD.four_mul_error_le_inv_two_T
  have hTPos : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 hTPos.le
  have hOneDivFourTEq : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := Setup2.RationalApproximantFamily.mono w ζ hD.scale_upper_bound hD.height_bound_or_degenerate
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end ZeroEstimates
