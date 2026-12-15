/- Reading edition
Bounds a window error expression by 1/(2T) under polynomial scale window data, and uses it
to derive interval approximant existence from the scale window indicator bound.
-/

module
public import P.ZeroEstimates.I.IntervalProfileApproximation
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.R.RationalApproximantExitAndTauMonotonicity
public import P.ZeroEstimates.W.WeightedApproximationTransport
public import P.ZeroEstimates.P.PlainLimitApproximationBasics
public import P.ZeroEstimates.A.ApproximationStabilityUnderWeightChanges
public import P.ZeroEstimates.U.UniformResidueWitnesses
public import P.ZeroEstimates.A.ApproximantMonotonicity
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.P.PolynomialScaleWindowEstimates
public import P.ZeroEstimates.G.GluedIndicatorWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

private theorem window_error_le_inv_two_T {c : ℕ} {T lam lo hi S : ℝ} (hD : PolynomialScaleWindow.Data2 c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.ten_pow_five_le_T
  have hTPos4 : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.hundred_mul_T_sq_le_S
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have hInvTwoTEq : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have hInvTPos : 0 < T⁻¹ := inv_pos.2 hTPos4
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [hInvTwoTEq]
  nlinarith [hsq, h1, hInvTPos, hi1]

set_option maxHeartbeats 800000 in
theorem scaleWindowBound_of_indicatorBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : IntervalProfileApproximation L) :
    IntervalApproximantExists L := by
  obtain ⟨width, hW⟩ := h
  refine ⟨PolynomialScaleWindow.to_exp_poly (width + 4), ?_⟩
  intro w β T hT hCLogT n j lam lo hi Y Y₀ ω q _ hNScale hjn hLamBound hlo hlh hhi hwi hProd hLogY hΛ hYPowMulLe hQLeT
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (width + 4 + 1) := ⟨_, rfl⟩
  have hSNonempty : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.weightSum3
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hc0 : PolynomialScaleWindow.to_exp_poly (width + 4) ≠ 0 := by have := PolynomialScaleWindow.one_le_scale_exponent (width + 4); omega
  have hTLeLam : T ≤ lam := (le_self_pow₀ hOneLeT hc0).trans hLamBound
  have hOneLeLam : (1 : ℝ) ≤ lam := by linarith
  have hLamLePow : lam ≤ lam ^ PolynomialScaleWindow.to_exp_poly (width + 4) := le_self_pow₀ hOneLeLam hc0
  have hOneLeLamPow : (1 : ℝ) ≤ lam ^ PolynomialScaleWindow.to_exp_poly (width + 4) := one_le_pow₀ hOneLeLam
  have hPrimeLower := (hwi P₀ hP₀).1
  have hPrimeUpper := (hwi P₀ hP₀).2
  have hYPos : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.primeGe P₀ hP₀
    linarith
  have hYLeExpT : Y ≤ Real.exp T := by
    rw [← Real.exp_log hYPos]; exact Real.exp_le_exp.2 hLogY
  have hD : PolynomialScaleWindow.Data2 (width + 4) T lam lo hi S := ⟨hT, hLamBound, hlo, hlh, hhi, by linarith, hS⟩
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
      _ ≤ Y ^ n * lam ^ PolynomialScaleWindow.to_exp_poly (width + 4) := le_mul_of_one_le_right hYPowNonneg hOneLeLamPow
      _ ≤ q := hYPowMulLe
  have hS0 : 0 < S := by linarith [hD.one_le_S]
  have hOneLeHundredTSq : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hTLeHundredTSq : T ≤ 100 * T ^ 2 := by nlinarith
  have hHundredLeHundredTSq : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.supportedSet := Setup2.card_index_le_scale w
  have hDNonneg : 0 ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) hcard
  have hDTenthLeS : w.supportedSet ^ 10 ≤ S := by
    calc w.supportedSet ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ hDNonneg hCLogT 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (width + 4 + 1) := pow_le_pow_right₀ hOneLeHundredTSq (by omega)
      _ = S := hS.symm
  have hIn : w.Support2 ω := hProd.2.1
  have hreg : w.GrowthScale ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.hundred_mul_T_sq_le_S], hD.S_pow_fifty_le_hi_S_pow_fifty, hD.log_hi_S_pow_fifty_le_S, hD.hi_S_pow_fifty_pow_thousand_le.trans hΛ⟩, hIn, hDTenthLeS⟩
  have hst : HasUniformProfileBounds ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => glue_isBounded hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.one_le_S,
      fun P hP => (hNLogPrimeLeT P hP).trans hD.T_le_S⟩
    have h1 : ((glue2 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast glue_le_one j _ m μ
    linarith [hD.one_le_S]
  have hConstQSpec : w.SizeParams ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans hCLogT) hLogQLeT (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.hundred_mul_T_sq_le_S, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ PolynomialScaleWindow.to_exp_poly (width + 4) := mul_le_mul (hPrimePowLeYPow P hP) hD.four_mul_S_pow_twenty_le_lam_pow (by positivity) hYPowNonneg
      _ ≤ q := hYPowMulLe⟩
  have hHundredTSqPowLe : (100 * T ^ 2) ^ width ≤ (100 * T ^ 2) ^ (width + 4) := pow_le_pow_right₀ hOneLeHundredTSq (by omega)
  have hHiSPowLe : (hi * S) ^ width ≤ (hi * S) ^ (width + 4) := pow_le_pow_right₀ hD.one_le_hi_mul_S (by omega)
  have hHiNonneg : 0 ≤ hi := by linarith [hD.one_le_hi]
  have hHasPt : w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ width) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => glue2 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact glue_zero _
      rw [hz]
      intro X _
      exact (w.approx_zero_weights ω hS0.le n _).mono (mul_nonneg hHiNonneg (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ PolynomialScaleWindow.to_exp_poly (width + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ hOneLeT)
      have hYBaseNonneg : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have hYBaseLtPrime : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hProd.1 P₀ hP₀).1
      have hYBaseLeY : (Y₀ : ℝ) ≤ Y := by linarith
      have hLamPowLeTwiceYBase : lam ^ PolynomialScaleWindow.to_exp_poly (width + 4) ≤ 2 * Y₀ := by
        nlinarith [(hProd.1 P₀ hP₀).2, mul_le_of_le_one_right hYBaseNonneg hinv]
      have hSc : (S ^ (width + 4))⁻¹ ≤ (S ^ width)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.one_le_S    (by omega))
      have hProdMono : w.HasVanishingLift ω Y₀ (S ^ width)⁻¹ := Setup2.HasVanishingLift.mono w (hD.inv_T_pow_scale_le_inv_S_pow_c.trans hSc) hProd
      have hNLogTwiceYBaseLe : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) hYPos.ne'] at e
          linarith [Real.log_two_lt_d9]
        have hLogTwiceYBaseNonneg : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul hNScale hl hLogTwiceYBaseNonneg (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have hHiSPowLeYBase : (hi * S) ^ (width + 4) ≤ Y₀ := by linarith [hD.two_mul_hi_S_pow_c_le_lam_pow]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (width + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ hYBaseNonneg hYBaseLeY n) hD.hi_S_pow_c_le_lam_pow
          (pow_nonneg (by linarith [hD.one_le_hi_mul_S]) _) hYPowNonneg).trans hYPowMulLe
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ width ≤ q :=
        (mul_le_mul_of_nonneg_left hHiSPowLe (pow_nonneg hYBaseNonneg n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.lo_pos, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left hHiNonneg hD.one_le_S)
      have hRatioPowLeLo : (S * hi / lo) ^ width ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.dyadic_window_pow_le_lo
      have hQLeExpHundredTSq : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := hQLeT.trans (Real.exp_le_exp.2 hTLeHundredTSq)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (hCLogT.trans hTLeHundredTSq) hHundredLeHundredTSq
        (hHundredTSqPowLe.trans hD.scale_base_pow_c_le_S) hProdMono hNLogTwiceYBaseLe hj hjn hD.one_le_lo hRatioPowLeLo hlh (hHiSPowLe.trans hHiSPowLeYBase)
        (hHiSPowLe.trans (hD.hi_S_pow_c_le_lam_pow.trans hΛ)) hq'' hQLeExpHundredTSq
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos hOneLeHundredTSq
  have hB : hi * (100 * T ^ 2) ^ width ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left hHundredTSqPowLe hHiNonneg).trans hD.hi_mul_base_pow_c_le_hi_S_pow_fifty
  have hExit := hHasPt.exit hreg hst hConstQSpec hB (by positivity) he1
  have hExistsEForPrime : ∀ X : SampleDomain → ResidueVector w.D q, Uniform2 X → ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n),
      w.nearResidues P n (tau2 S) E (w.galoisIntegerLift β X) := by
    intro X hX P hP
    have hSp : P ∈ w.SubFamily := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.exists_nondegenerate_mod_approx2 hSp (n := n) (β := β) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (hConstQSpec ()).2 P hP
    have hSTwentyPos : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have hPrimePowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold tau2
    rw [inv_pow, div_le_iff₀ hQPos]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ hSTwentyPos.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hPrimePowNonneg hSTwentyPos.le]) (inv_nonneg.2 hSTwentyPos.le)
  obtain ⟨ζ⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono_tau_of_residue_bounds (glue_isBounded hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => glue_le_one j _ i μ) (S := T) hNLogPrimeLeT hD.tau_S_le_inv_T_pow_four hD.inv_T_pow_four_le_quarter hExistsEForPrime hExit
  have hDConsequences := window_error_le_inv_two_T hD
  have hDScale := hD.four_mul_error_le_inv_two_T
  have hTPos4 : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 hTPos4.le
  have hHiPowAddSPowLe : hi * (100 * T ^ 2) ^ width + S ^ 30 ≤ lam * T ^ PolynomialScaleWindow.to_exp_poly (width + 4) := by
    nlinarith [hD.height_bound_or_degenerate, mul_le_mul_of_nonneg_left hHundredTSqPowLe hHiNonneg]
  obtain ⟨ζ', -⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w ζ hD.scale_upper_bound hHiPowAddSPowLe
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end ZeroEstimates.Field.Quantitative2
