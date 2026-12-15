/- Reading edition
Transfers local pairing lower bounds through a scaling identity and establishes
logarithmic, quadratic and fractional power estimates for the resulting errors.
-/

module
public import P.Zeta.P.PairedFrobeniusCoordinates
public import P.Zeta.G.GramLowerBoundFromFinitePointEstimates
public import P.Zeta.C.CapOrderAndPairingsAtInfinity
public import P.Zeta.L.LargeScaleCapPairingBounds
public import P.Zeta.C.CapPairingBoundsAtRootsAndZero
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.C.CapGramBoundAgainstOppositeLift
public import P.Zeta.C.CapCoordinateDegreeAndNormBounds
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.O.OppositeFiltrationsForCapShifts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Auxiliary7.localPairing_lower_of_pullback {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {Λ : FrobeniusData K} {ζ ζ' : ProjectiveFiltration Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (hPairingScale : ∀ s z, ProjectiveFiltration.localPairing s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * ProjectiveFiltration.localPairing (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ ProjectiveFiltration.localPairing s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ ProjectiveFiltration.localPairing s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, hPairingScale, hs]
  have hNNe : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem Auxiliary7.log_one_add_le_sq_of_le_pow {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hOneLePow : 1 ≤ T ^ 62 := one_le_pow₀ hOneLeT
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem Auxiliary7.le_of_sq_le_of_one_le2 {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (hDataZ : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem Auxiliary7.quantitative_error_bound {x coords4 hPos13 auxBound6 scaleFactor4 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hOneLeZ : 1 ≤ coords4) (hNPos7 : 0 ≤ hPos13)
    (hUNonneg : 0 ≤ auxBound6) (hN : hPos13 ≤ coords4) (hU : auxBound6 ≤ coords4) (hBetaPos5 : 0 < β) (hBetaLeA3 : β ≤ scaleFactor4) (hθ : 0 ≤ θ) :
    x ^ 2 * (hPos13 + auxBound6) / 2 + 12 * (scaleFactor4 * (coords4 + 1) * x ^ 8 + 20 * coords4 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * scaleFactor4) +
        2 * ((coords4 + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * coords4 ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < scaleFactor4 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have hLeCube : coords4 ≤ coords4 ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
  have t1 : x ^ 2 * (hPos13 + auxBound6) / 2 ≤ coords4 ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show hPos13 + auxBound6 ≤ 2 * coords4 by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (scaleFactor4 * (coords4 + 1) * x ^ 8 + 20 * coords4 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * scaleFactor4) ≤
      12 * (coords4 + 1) * x ^ 4 + 240 * coords4 ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * coords4 ^ 3 * β * x ^ 20 ≤ 20 * coords4 ^ 3 * scaleFactor4 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left hBetaLeA3 (by positivity : (0 : ℝ) ≤ 20 * coords4 ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (coords4 + 1) * x ^ 4 + 240 * coords4 ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * scaleFactor4) =
        12 * (scaleFactor4 * (coords4 + 1) * x ^ 8) + 12 * (20 * coords4 ^ 3 * scaleFactor4 * x ^ 20) := by ring
    rw [e1]
    linarith
  have hDivEq : 2 * ((coords4 + 1) * x ^ 8) / x ^ 2 = 2 * (coords4 + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have hQuarticLe : 12 * (coords4 + 1) * x ^ 4 ≤ 24 * coords4 ^ 3 * x := by
    have := mul_le_mul (show coords4 + 1 ≤ 2 * coords4 ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hPow16Le : 240 * coords4 ^ 3 * x ^ 16 ≤ 240 * coords4 ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * coords4 ^ 3)
    linarith
  have hSexticLe : 2 * (coords4 + 1) * x ^ 6 ≤ 4 * coords4 ^ 3 * x := by
    have := mul_le_mul (show coords4 + 1 ≤ 2 * coords4 ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (hPos13 + auxBound6) / 2 + 12 * (scaleFactor4 * (coords4 + 1) * x ^ 8 + 20 * coords4 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * scaleFactor4) +
      2 * ((coords4 + 1) * x ^ 8) / x ^ 2 ≤ 269 * coords4 ^ 3 * x := by
    rw [hDivEq]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have hCubeLeRpow : coords4 ^ 3 ≤ coords4 ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeZ (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hRootNonneg : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have hCubeNonneg : 0 ≤ coords4 ^ 3 := by positivity
  have hCubeBound2 : 269 * coords4 ^ 3 ≤ 10 ^ 6 * coords4 ^ (10 ^ 6 : ℝ) := by linarith
  have hXLeRoot : 269 * coords4 ^ 3 * x ≤ 269 * coords4 ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have hScaledLe := mul_le_mul_of_nonneg_right hCubeBound2 hRootNonneg
  linarith

end ZetaTheory.SmallDigitFold
