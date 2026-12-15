/- Reading edition
Combines box cut and rational approximations with projected level comparisons and shift
estimates to construct the successor column while controlling accumulated errors.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.PrimeCoordinates.E.EquivariantProjectionAndEntropyBounds
import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent
import P.PrimeCoordinates.M.ModularDigitCouplingsAndCenteredShears
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (logT encoding_of_combined_input etaOfScale invLogPow residueRatio)

section Order
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem approxLe_smul {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (h : ApproxLe δ x y) (c : ℝ≥0) :
    ApproxLe (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_box, ← smul_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem approxLe_mono_error {δ δ' : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (h : ApproxLe δ x y) (hδ : δ ≤ δ') : ApproxLe δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem symmetric_smul2 {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E :=
  ⟨EquivariantPartitions.eqv_smul hx.eqv c, fun E hE => (hx.outputNode E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem le_trans_approxLe (hT : ApproxShiftTransfer) {b : ℝ} {x y z : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y)
    (hz : Eqv z) (h : Le x y) (h' : ApproxLe b y z) : ApproxLe (2 * b) x z :=
  approx_le_iff_shift_invariant.2 fun E' hEPrime => by
    simpa using hT hx hy (hz.perm_apply_eq_of_fixes_torsion hEPrime) (app_le_app_iff.1 h) (approx_le_iff_shift_invariant.1 h' E' hEPrime)

private theorem approxLe_trans_le (hT : ApproxShiftTransfer) {b : ℝ} {x y z : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y)
    (hz : Eqv z) (h : ApproxLe b x y) (h' : Le y z) : ApproxLe (2 * b) x z :=
  approx_le_iff_shift_invariant.2 fun E' hEPrime => by
    simpa using hT hx hy (hz.perm_apply_eq_of_fixes_torsion hEPrime) h (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h') E' hEPrime)

omit [NeZero p] in
private theorem norm_le_scaled_sqrt_log_card {x : (SampleDomain → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : EquivariantPolarFamily x)
    (h : Le x fun E => R • partitionValue W E) {E : SampleDomain → Γ} (hE : Uniform2 E) :
    norm2 (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (partitionValue W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := EquivariantPartitions.norm_le_sqrt_log_card (symmetric_smul2 hx R⁻¹) h' hE
  rw [normOf_smul] at key
  have hR' : (0 : ℝ) < R := hR
  calc norm2 (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * norm2 (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section InfiniteDepthScaling
variable [logT] {n a : ℕ} {s : Sc}

private theorem level_induction_scale_bounds (h : IsBounded2 n a s) :
    (10 : ℝ) ^ 6 ≤ encoding_of_combined_input s ∧ (2 : ℝ) ^ n ≤ s.J ∧ encoding_of_combined_input s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      encoding_of_combined_input s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, haLe4, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ encoding_of_combined_input s := (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans hT
  have htLower : 1 ≤ encoding_of_combined_input s := le_trans (by norm_num) ht
  have hE : encoding_of_combined_input s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ htLower h.exponent).trans haLe4
  have hLamBound2 : 1 ≤ s.lam := (one_le_pow₀ htLower).trans hE
  have hLamJ : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ hLamBound2 logT.hBeGe).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ hLamBound2 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ htLower (by nlinarith)).trans hE, hLamBound2, hLamJ, hE⟩
  calc (2 : ℝ) ^ n ≤ encoding_of_combined_input s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ encoding_of_combined_input s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ htLower (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans hLamJ)

private theorem sizeParams_integerLift_of_budget_le (h : IsBounded2 n a s) {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X)
    (hq : s.budget n 10 1 ≤ q) : SizeParams s n 10 (lift2 X) := by
  obtain ⟨-, hDoubleJ, -, hLamBound2, hLamJ, -⟩ := level_induction_scale_bounds h
  have hIndexJ : 1 ≤ s.J := hLamBound2.trans ((le_self_pow₀ hLamBound2 (by norm_num)).trans hLamJ)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.budget n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.budget, Sc.base_proof, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ hIndexJ (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hIndexJ)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := FiniteProbability.exists_subquotient_orderHom hm hX (FiniteProbability.indep_const_unit hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : project2 ((p.1 : ℕ) ^ n) (lift2 X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [project2, lift2]
  rw [hrs]
  refine hτ.trans ?_
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hJEstimate : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ hqPos2, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ hJEstimate]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 hJEstimate]
  linarith
end InfiniteDepthScaling

section CutParameters

private theorem sqrt_le_of_le_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem initial_column_error_bounds {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (h6 : t ^ 6 ≤ ε ^ 3 * l) (hSigma : 0 ≤ σ) (hσ1 : σ ≤ 1) (hSigmaSq : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (hIndexJ : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have htLower : 1 ≤ t := le_trans (by norm_num) ht
  have hSq : 1 ≤ t ^ 2 := one_le_pow₀ htLower
  have hP0 : 0 ≤ P := by linarith
  have hRhoPos : 0 ≤ ρ := by linarith
  have hThetaPos : 0 ≤ Θ := by linarith
  have htEps : t * ε ≤ 1 := by rw [← hSigmaSq]; nlinarith
  have hLeOne : ε ≤ 1 := by nlinarith
  have hEpsLe2 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le hSigma two_ne_zero).1 (by rw [hSigmaSq]; nlinarith)
  have hPAux : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have hSubMem : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) hSq
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have hLamBound2 : 1 ≤ l := by linarith
  have hLowerBound : 0 ≤ l := by linarith
  have hEpsilonThird : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hEpsMul : t ^ 6 ≤ ε * l := h6.trans (mul_le_mul_of_nonneg_right hEpsilonThird hLowerBound)
  have htBound3 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ htLower (by norm_num))
  have hEpsMulLe : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have hLower4 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have hPSigmaLower : 30 ≤ P * σ * l := hLower4.trans hed
  have hPowBound5 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have hP4 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [hSigmaSq]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right hP4 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hLower4 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_of_le_sq (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have hSqrtLe4 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left hPowBound5 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt hRhoPos
    have hCombined3 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have hRhoDiff : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have hComp3 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed hRhoPos
  have hRhoEpsLower : 30 ≤ ρ * (P * ε * l) := hLower4.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hThetaBound4 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have hThetaAux3 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have hRhoMulLe := mul_le_mul_of_nonneg_left hs1 hRhoPos
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have hPEpsLe : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have hStrict : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le hLamBound2 hSq
  have hOneLePow2 : 1 ≤ l ^ 255 := one_le_pow₀ hLamBound2
  have hPowMono2 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ hLamBound2 (by norm_num)
  have hMulPowLeJ : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ hLamBound2 (by norm_num)
      _ ≤ J := hIndexJ
  have hRhoPSqNonneg : 0 ≤ ρ * P * t ^ 2 := by positivity
  have hPLeMulSq : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 hSq
  have hPow18 : 18 * P * t ^ 2 ≤ l := by linarith
  have hPow20 : 20 * (ρ * P) ≤ l := by linarith
  have hGrowth : 9 * P ≤ l := by linarith
  have hMulRight := mul_le_mul_of_nonneg_right hPow18 hLowerBound
  have hForty := mul_le_mul_of_nonneg_right hl hLowerBound
  have hPowMulBound := mul_le_mul_of_nonneg_right hPow20 (by positivity : 0 ≤ l ^ 255)
  have hGrowthMul := mul_le_mul_of_nonneg_right hGrowth (by positivity : 0 ≤ l ^ 255)
  have hAX := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have hNondegPair := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have hThetaLe4 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have hThetaMulPow := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have hThetaMul := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨hLower4, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end CutParameters

private theorem abs_integerLift_le_modulus2 {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : |(lift2 X ω : ℝ)| ≤ q := by
  simp only [lift2]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem successor_column (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds) (exists_aux_family : threePointCutEstimate)
    (hRatApprox : RationalApproximation) (hChooseY : ProjectedCutExistence) (hCompare4 : ProjectedCutComparison) (low_estimates : ShiftedParameterComparison)
    (high_estimates : IteratedPreEstimate) (hTransfer3 : ApproxShiftTransfer) (hScaledApprox : ApproximationShiftBounds)
    (hLiftY : ShiftLevelExistence) (hLowEstimate : ShiftLevelLowerBound) (hHighEstimate : ProjectedUpperComparison) : SuccessorColumn := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, hP3, hyAux4, hyL⟩ := h1
  obtain ⟨y', hyPrime, hyPrimeProp, hyPrimeApprox⟩ := h0
  have hScale10 := hPrimeBounds hadm
  obtain ⟨hRhoIneq, hDepthBound, h6, hsq, -, -, hAlgSize, hlog⟩ := hScaleBounds hadm
  obtain ⟨ht, -, hParamBound, hLamBound2, hLamJ, hExp⟩ := level_induction_scale_bounds hadm
  have htLower : 1 ≤ encoding_of_combined_input s := le_trans (by norm_num) ht
  have hPos12 : 0 ≤ encoding_of_combined_input s := by linarith
  have hOneLeRho : (1 : ℝ) ≤ widthDenominator n a s := by exact_mod_cast hRhoIneq
  have hε : 0 < firstErrorBound n a s := pow_pos (inv_pos.2 (by linarith)) _
  have hThetaOne : 1 ≤ auxiliary_structure_of_components a s := by linarith
  have hSigma := Real.sqrt_nonneg (encoding_of_combined_input s * firstErrorBound n a s)
  have hσ1 : √(encoding_of_combined_input s * firstErrorBound n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) hThetaOne]
  have hSigmaSq : √(encoding_of_combined_input s * firstErrorBound n a s) ^ 2 = encoding_of_combined_input s * firstErrorBound n a s := Real.sq_sqrt (by positivity)
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ encoding_of_combined_input s := (ArithmeticCore.Scales.le_T (n : ℝ)).trans hadm.ok.1
  have hPowLe : 40 * (widthDenominator n a s : ℝ) * auxiliary_structure_of_components a s ^ k * encoding_of_combined_input s ^ 2 ≤ s.lam := by
    have hScaleCoeEq : (widthDenominator n a s : ℝ) = 8 * n * encoding_of_combined_input s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : auxiliary_structure_of_components a s ^ k ≤ encoding_of_combined_input s ^ ((2 * a + 2) * n) := by
      rw [auxiliary_structure_of_components, ← pow_mul]
      exact pow_le_pow_right₀ htLower (Nat.mul_le_mul_left _ (by omega))
    have hCubeLower2 : (320 : ℝ) ≤ encoding_of_combined_input s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [hScaleCoeEq]
    calc 40 * (8 * n * encoding_of_combined_input s ^ (2 * a)) * auxiliary_structure_of_components a s ^ k * encoding_of_combined_input s ^ 2
        ≤ 40 * (8 * encoding_of_combined_input s * encoding_of_combined_input s ^ (2 * a)) * encoding_of_combined_input s ^ ((2 * a + 2) * n) * encoding_of_combined_input s ^ 2 := by gcongr
      _ = 320 * encoding_of_combined_input s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ encoding_of_combined_input s ^ 3 * encoding_of_combined_input s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = encoding_of_combined_input s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ encoding_of_combined_input s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ htLower (by nlinarith)
      _ ≤ s.lam := hExp
  obtain ⟨n1, hFirstBound4, sampleDegrees, hPeriod2, hPeriod3, hMonoLeft, hSmall, hDenomNeZero, hSmallVal, hRatioZeroOne, hUniformBound, hFirstBound2, hRatioOneThreeNe⟩ :=
    initial_column_error_bounds (e := auxiliary_structure_of_components a s ^ k * firstErrorBound n a s * s.lam) (d := auxiliary_structure_of_components a s ^ k * √(encoding_of_combined_input s * firstErrorBound n a s) * s.lam) ht hOneLeRho
      hDepthBound hε h6 hSigma hσ1 hSigmaSq (one_le_pow₀ hThetaOne) hPowLe hLamJ rfl rfl
  rw [← show s.invLambdaPow 1 = s.lam⁻¹ ^ 1 from rfl] at hDenomNeZero hSmallVal
  set θ := upperLevel (enlargedWidth n a s) s.lambdaNNReal with hThetaDef
  have h7 : ∀ p : PowerOfTwoConstraints 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (hScale10 p).1.hSevenLe
  choose y₄ hSpec2 using fun p => hChooseY (W := (𝒮 p).W) θ (h7 p) (hP3 p) (hyPrime p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ enlargedWidth n a s := add_nonneg (by unfold etaOfScale; positivity) (by positivity)
    rw [hThetaDef, upperLevel, Real.coe_toNNReal', hLamCoeEq]
    exact max_le (by nlinarith) (by linarith)
  have hScaleMono : ∀ {i i' : ℕ}, i ≤ i' → s.budget n 10 i ≤ s.budget n 10 i' := fun h => by
    have hb : 1 ≤ s.base_proof n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := hLamBound2.trans ((le_self_pow₀ hLamBound2 (by norm_num)).trans hLamJ)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have hTwoLe4 := s.two_le_budget n 10 1
  have hScaleBound3 := s.two_le_budget n 10 (2 * n + 50 - k)
  have : NeZero (s.budget n 10 1) := ⟨by omega⟩
  have : NeZero (s.budget n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := exists_box_of_distinct_indices hScaleBound3 hTwoLe4 (hXLoc := 0) (hYAux2 := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : Uniform2 B.X := ImportedChain.nondegenerate_coord2 hScaleBound3 B.hXLoc
  have hY : Uniform2 B.Y := ImportedChain.nondegenerate_coord2 hTwoLe4 B.hYAux2
  have hPowSucc : Uniform2 B.pointAtSix := hX.rename2 _
  have h1K : s.budget n 10 1 ≤ s.budget n 10 (2 * n + 50 - k) := hScaleMono (by omega)
  obtain ⟨u1, huOne, huOneSpec⟩ := hyL (lift2 B.X) (sizeParams_integerLift_of_budget_le hadm hX h1K) (abs_integerLift_le_modulus2 B.X)
  obtain ⟨u0, hElementMem, huZeroSpec⟩ := hyPrimeApprox (lift2 B.Y) (sizeParams_integerLift_of_budget_le hadm hY le_rfl)
    fun ω => (abs_integerLift_le_modulus2 B.Y ω).trans (by exact_mod_cast hScaleMono (by omega))
  obtain ⟨u, b, hu, hFamily3, hb3⟩ := exists_aux_family (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ huOne hElementMem hFirstBound4 sampleDegrees n1 (fun p => ⟨hP3 p, hyPrime p⟩) hSpec2 huOneSpec huZeroSpec
  have hJ1 : (1 : ℝ) ≤ s.J := hLamBound2.trans ((le_self_pow₀ hLamBound2 (by norm_num)).trans hLamJ)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : PowerOfTwoConstraints 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (hScale10 p).2.2.2.trans (by
      have : (s.budget n 10 1 : ℝ) ≤ s.budget n 10 (2 * n + 49 - k) := by exact_mod_cast hScaleMono (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.budget n 10 1)])
  have hsize : ∀ p : PowerOfTwoConstraints 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.budget n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.budget n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (hScale10 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.budget n 10 1 : ℝ) ≤ s.budget n 10 (2 * n + 49 - k) := by exact_mod_cast hScaleMono (by omega)
      linarith only [this, h2, h3]
    · have := hAlgSize (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.budget n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast hScaleMono (by omega)
      have hpos : (0 : ℝ) < s.budget n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.budget n 10 (2 * n + 50 - k))
      have hLowerBound : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.two_le_budget n 10 (3 *       n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have hlBound2 : s.lam ≤ s.J := (le_self_pow₀ hLamBound2 (by norm_num)).trans hLamJ
      calc Real.log (s.budget n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left hLowerBound (by linarith only [hn1])
        _ ≤ s.J := by linarith only [hlog, hParamBound, hlBound2]
  have hbApprox : ∀ p, ShiftModelParameters B.pointAtSix id (b p) (j + 1) (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPowSucc.1, hPowSucc, hFamily3 p, hsize p⟩
  have hSource : ∀ p, ShiftModelParameters B.pointAtSix id (widthDenominator n a s • b p) (j + 1) (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPowSucc.1, hPowSucc, EquivariantPartitions.fixed_smul (hFamily3 p) _, hsize p⟩
  have hForallE := fun p (hp : ∀ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E →
      prob (fun ω => E ω ≠ project2 _ (lift2 B.pointAtSix) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (auxiliary_structure_of_components a s ^ k * firstErrorBound n a s * s.lam)) =>
    hScaledApprox (widthDenominator n a s) (hScale10 p).1 hj1 (hbApprox p) (hSpec2 p).1 (hpn p) hp
  choose Y hY3 using fun p => hLiftY (W := (𝒮 p).W) s.lambdaNNReal (hSource p)
  have hMain2 : ForMostGoodPrimes (2 * (9 * auxiliary_structure_of_components a s ^ k * firstErrorBound n a s) + s.invLambdaPow 1) fun p =>
      dist (A.restrictValue p.1 (widthDenominator n a s • u)) ((𝒮 p).shiftIncrement (widthDenominator n a s • b p)) ≤
        widthDenominator n a s * (7 * (auxiliary_structure_of_components a s ^ k * firstErrorBound n a s * s.lam)) ∧
      ApproxPrimeShift B.pointAtSix id (widthDenominator n a s • b p) (j + 1) (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * widthDenominator n a s * (12 * (auxiliary_structure_of_components a s ^ k * firstErrorBound n a s * s.lam))) :=
    hb3.mono le_rfl fun p hp => ⟨by
      rw [ArithmeticModel.reduce_smul, ImportedHeightTransferSite.pushforward_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hp.1 (widthDenominator n a s).2, (hForallE p hp.2.2).1⟩
  obtain ⟨hGrowthLower, hGrowthUpper⟩ := hRatApprox (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1) (Q := s.budget n 10 (2 * n + 50 - k))
    (Z := B.pointAtSix) (x := id) (v := widthDenominator n a s • u) (b := fun p => widthDenominator n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (hScaleMono (by omega)) (hu.smul hA _) hPeriod2 hPeriod3 hSource hY3 hMain2
  refine ⟨Y, fun p => (hY3 p).1, ?_, fun V hV hVSpec => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at hVSpec
    obtain ⟨w, hw, hFieldL⟩ := hGrowthUpper V hV hVSpec
    rw [pow_succ (auxiliary_structure_of_components a s) k]
    exact ⟨w, hw.mono hMonoLeft hSmall, hFieldL.mono hSmallVal hRatioOneThreeNe⟩
  rw [pow_succ (auxiliary_structure_of_components a s) k, Nat.add_sub_add_right]
  refine (((hyAux4.conj2 hyPrimeProp).conj2 hb3).conj2 hGrowthLower).mono hDenomNeZero fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans hFirstBound2⟩
  ·
    obtain ⟨hLowBound3, hqAux4, hLowBound2⟩ := low_estimates (L := T.low p) (hScale10 p).1 (hScale10 p).2.2.1 (hScale10 p).2.1 hRhoIneq rfl hjn
    have hLowComp := (hCompare4 (h7 p) hqAux4 (hP3 p) (hyPrime p) (hSpec2 p) hPos12 Hc.2.1).1 H1.1 H0.1
    have r := symmetric_smul2 hqAux4.symmetric2.1 s.lambdaNNReal
    have hEquivEstimate := le_trans_approxLe hTransfer3 r.eqv (symmetric_smul2 hqAux4.symmetric2.2.2 _)
      (EquivariantPartitions.eqv_smul (hSpec2 p).1 _) hLowBound2 (approxLe_smul hLowComp (widthDenominator n a s))
    have lm := hLowEstimate (hScale10 p).1 hj1 (hSource p) (hY3 p) r (hqAux4.le.1.smul s.lambdaNNReal)
      ((hForallE p Hc.2.2).2.1 _ _ r.eqv (hqAux4.le.1.smul s.lambdaNNReal) hEquivEstimate)
    exact approxLe_mono_error lm (by rw [hLamCoeEq]; exact hRatioZeroOne)
  ·
    obtain ⟨hU2, hSizeEstimate, hHighBound, hHighAux⟩ := high_estimates (L := T.high p) (i := j - k) (j := j) (hScale10 p).1 (hScale10 p).2.2.1 hRhoIneq
      (Nat.sub_le j k) hjn
    have hShiftIndex := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at hShiftIndex
    have hComparison7 := (hCompare4 (h7 p) hSizeEstimate (hP3 p) (hyPrime p) (hSpec2 p) hPos12 Hc.2.1).2 hShiftIndex H0.2.1
    have hR : (0 : ℝ≥0) < upperScaleNN (enlargedWidth n a s) s.lambdaNNReal :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, hLamCoeEq]; linarith) (hScale10 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ encoding_of_combined_input s := by
      refine sqrt_le_of_le_sq hPos12 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have hjnAux : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right hjnAux hp0).trans (hScale10 p).1.partitionEntropy.1
    have hNormBound : ∀ E : SampleDomain → ZMod ((p.1 : ℕ) ^ (j + 1)), Uniform2 E →
        norm2 (widthDenominator n a s • hU2 E) ≤ 2 * widthDenominator n a s * s.lambdaNNReal * encoding_of_combined_input s := fun E hE => by
      rw [normOf_smul, hLamCoeEq]
      have h1 := norm_le_scaled_sqrt_log_card hR hSizeEstimate.symmetric2.2.2 hSizeEstimate.le.2.2 hE
      have h2 : (upperScaleNN (enlargedWidth n a s) s.lambdaNNReal : ℝ) ≤ 2 * s.lam := by
        rw [← hLamCoeEq]; exact_mod_cast (hScale10 p).1.le.2.2
      have h3 : norm2 (hU2 E) ≤ 2 * s.lam * encoding_of_combined_input s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (widthDenominator n a s : ℝ) * norm2 (hU2 E) ≤ widthDenominator n a s * (2 * s.lam * encoding_of_combined_input s) :=
            mul_le_mul_of_nonneg_left h3 (widthDenominator n a s).2
        _ = _ := by ring
    have hMulMono := hHighEstimate (hScale10 p).1 hj1 (hSource p) (hY3 p) (symmetric_smul2 hSizeEstimate.symmetric2.2.2 _) hRhoIneq hNormBound hHighBound
      ((hForallE p Hc.2.2).2.2 hU2 _ hComparison7) Hp
    have hz : EquivariantPolarFamily (model_integral_le_pow (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).symmetric2
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (high_estimates (L := T.high p) (i := i) (j := j) (hScale10 p).1 (hScale10 p).2.2.1 hRhoIneq (by omega) hjn).choose_spec.1.symmetric2.1
    have hAngleMono := approxLe_trans_le hTransfer3 (hY3 p).1 hHighBound (EquivariantPartitions.eqv_smul hz.eqv _) hMulMono hHighAux
    exact approxLe_mono_error hAngleMono (by rw [hLamCoeEq]; exact hUniformBound)

end ArithmeticCore.E.PreliminaryApproximation
