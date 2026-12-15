/- Reading edition
Combines orthogonality, closure lemmas, log window and scale existence results, and an
error budget to bound the squared norm minus an error by a Gram pairing for mixed
approximants.
-/

module

public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.E.ExistenceOfStepApproximants
public import P.Zeta.M.MixedApproximantDistance
public import P.Zeta.C.CrossEnergyGramLowerBound
public import P.Zeta.S.ShiftInvariantApproximantBounds
public import P.Zeta.R.RegularGramCrossEnergy
public import P.Zeta.B.BoxSumAndCrossEnergyLinearity
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.Zeta.I.IndependentPartitionBoxDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep.LowerBound3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

theorem gram_partition_eq_zero_of_indep {w : ZeroEstimates.Setup2} {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.mean2 = 0) (hfix : Invariant2 Z y) : pairing2 y (partitionValue w.A.toEquivariantModel Z') = 0 := by
  have hNPos7 : InFixedPolar (0 : w.A.M.F) := fun p _ => by simp
  have h' := (indep_product_formulas h (polar_of_firstMoment_eq_zero hy) hNPos7 (by rw [box_zero]; exact polar_of_firstMoment_eq_zero hy) hfix (stabilizer_fixed_closed_subcone Z).1.zero
    (stabilizer_fixed_closed_subcone Z').1.zero (partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) hZ')).2.1
  rw [box_zero, zero_box, inner_zero_right2, gram_zero_left4, add_zero] at h'
  exact h'

theorem isDecreasingProfile_smul6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem is_decreasing_profile_add2 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, hDistALe, az⟩ := ha
  obtain ⟨bm, ⟨B, hB⟩, hDistBLe, hBZero⟩ := hb
  refine ⟨fun m => (am m).add (bm m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hDistALe m μ) (hDistBLe m μ), fun m hm => ?_⟩
  simp [az m hm, hBZero m hm]

theorem isBandConstant_smul2 {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (h : inducedMap.IsBandConstant a) (t : ℝ≥0) : inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem isBandConstant_add {inducedMap : ExtendedGridPoint} {a b : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (hb : inducedMap.IsBandConstant b) :
    inducedMap.IsBandConstant (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem half_sum_le_upper {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem log_mem_window_of_bounds2 {T x : ℝ} (hT : 1 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hTPos4 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := width_params_exist

theorem exists_two_nested_scales2 {T : ℝ} (hT : 4 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hqLeExp : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hOneLeExp : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT5
  have hOneLeExpMulTPowTen : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeExp hOneLeTPowTen
  have hqLeExp2 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hqCastPos : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hqCastPos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hqLeExp
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hQUpper9, hQLower10⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, hQTwoLower3, hQTwoUpper⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul hOneLeExpMulTPowTen hOneLeTPowTen zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right hQUpper9 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hExpLeQ : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hOneLeTPowTen).trans hQLower10
  have hQLeQMulTPowTen : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hOneLeTPowTen
  have hQPos9 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hExpLeQ
  have hTPowElevenLeTwentyOne : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hQLeExpMulTPowTwentyOne : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hTPowElevenLeTwentyOne hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hQPos9, by exact_mod_cast (lt_of_lt_of_le hQPos9 (hQLeQMulTPowTen.trans hQTwoLower3)), ?_, hQTwoLower3,
    log_mem_window_of_bounds2 hOneLeT5 width_params_exist hExpLeQ hQLeExpMulTPowTwentyOne, log_mem_window_of_bounds2 hOneLeT5 width_params_exist (hExpLeQ.trans (hQLeQMulTPowTen.trans hQTwoLower3)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hqLeExp2 (by positivity)).trans hQLower10

theorem error_budget_le_lowDigitSum {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {N : ℝ} (hNPos7 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50 + PrimePowerApproximation.lowDigitSum sc 2 + N * (4 * PrimePowerApproximation.lowDigitSum sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      PrimePowerApproximation.lowDigitSum sc 3 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hLowDigitSumTwoEq : PrimePowerApproximation.lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hLowDigitSumThreeEq : PrimePowerApproximation.lowDigitSum sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hbNonneg : 0 ≤ b := Real.rpow_nonneg hTPos4.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hLowDigitSumLeB : PrimePowerApproximation.lowDigitSum sc 2 ≤ b := by rw [hLowDigitSumTwoEq]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hLowDigitSumTwoNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by rw [hLowDigitSumTwoEq]; exact Real.rpow_nonneg hTPos4.le _
  have hLowDigitSumLeOne : PrimePowerApproximation.lowDigitSum sc 2 ≤ 1 := by rw [hLowDigitSumTwoEq]; exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num)
  have hOneDivTLeB : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hsq : PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have hSBEquivPow : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add hTPos4]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have hTenRpowFiftyEqPow : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [hTenRpowFiftyEqPow]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have hNegRpowNonneg : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have hfin : 20 * (s * b) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    rw [hSBEquivPow, hLowDigitSumThreeEq, hsplit]; nlinarith
  have hErrorLeSixB : 4 * PrimePowerApproximation.lowDigitSum sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have hNErrorLeTwoSSixB : N * (4 * PrimePowerApproximation.lowDigitSum sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN hErrorLeSixB (by positivity) (by positivity)
  have hBLeMul : b ≤ s * b := le_mul_of_one_le_left hbNonneg hs1
  nlinarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep.LowerBound3

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem norm_sq_sub_le_gram_mixed (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {ζ₁ : CellStableFamily w sc q (p + (1 - lam) • g')} {ζ₂ : CellStableFamily w sc q' g} {ζ : CellStableFamily w sc q (p + (1 - lam) • g)}
    (hζ₁ : PrimePowerApproximation.CellApproximationBounds ζ₁) (hζ₂ : PrimePowerApproximation.CellApproximationBounds ζ₂) (hζ : PrimePowerApproximation.CellApproximationBounds ζ)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    norm2 (ζ.Y Z) ^ 2 - PrimePowerApproximation.lowDigitSum sc 3 ≤ pairing2 ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • partitionValue w.A.toEquivariantModel X') (ζ.Y Z) := by
  classical
  have hT := H.prime_power_scale_of_bounds
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hFourLeT : (4 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hqPos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hQPos9, hQTwoNonneg, hqLeQ, hQLeQTwo, ⟨hQLower10, hQUpper9⟩, ⟨hQTwoLower3, hQTwoUpper⟩⟩ :=
    LowerBound3.exists_two_nested_scales2 hFourLeT H.width_params_exist hqPos H.log_q_le
  haveI : NeZero Q := ⟨hQPos9.ne'⟩
  haveI : NeZero Q₂ := ⟨hQTwoNonneg.ne'⟩
  obtain ⟨⟨chi, hChiSpec⟩, ⟨approxA, hApproxASpec⟩, ⟨tile, hTileAux⟩, -, -⟩ := exists_step_approximants H
  have hZNondegenerate : Uniform2 Z := Uniform2.toPaired (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  have sp := H.toBoundedStep.1
  have sg := H.toBoundedStep.2.1
  have stop := H.toBoundedStep.2.2.2
  have hTileSupport := H.tiles.1
  have tg := H.tiles.2.1
  have hTilesAux := H.tiles.2.2.2
  have hScaledGSupport := LowerBound3.isDecreasingProfile_smul6 sg (1 - lam)
  have hScaledGTile := LowerBound3.isBandConstant_smul2 tg (1 - lam)
  have hSumSupport := LowerBound3.is_decreasing_profile_add2 sp hScaledGSupport
  have ta := LowerBound3.isBandConstant_add hTileSupport hScaledGTile
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have hpLeTop : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have hHalfSumSupport := LowerBound3.isDecreasingProfile_smul6 (LowerBound3.is_decreasing_profile_add2 sp hSumSupport) (1 / 2)
  have test_element_mem_direction_set := LowerBound3.isBandConstant_smul2 (LowerBound3.isBandConstant_add hTileSupport ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (LowerBound3.half_sum_le_upper hpa j μ).trans (hat j μ)
  obtain ⟨hpApprox⟩ := (H.exists_good_modulus p sp hTileSupport hpLeTop).1 Q hQLower10 hQUpper9
  obtain ⟨witnessQTwo⟩ := (H.exists_good_modulus p sp hTileSupport hpLeTop).1 Q₂ hQTwoLower3 hQTwoUpper
  obtain ⟨hSumApprox⟩ := (H.exists_good_modulus _ hSumSupport ta hat).1 Q hQLower10 hQUpper9
  obtain ⟨hTopApprox⟩ := (H.exists_good_modulus top stop hTilesAux fun _ _ => le_rfl).1 Q hQLower10 hQUpper9
  obtain ⟨witnessQ⟩ := (H.exists_good_modulus _ hHalfSumSupport test_element_mem_direction_set hm1).1 Q hQLower10 hQUpper9
  obtain ⟨approxFamily, hApproxFamilySpec⟩ := (H.exists_good_modulus _ hHalfSumSupport test_element_mem_direction_set hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => hTopApprox.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have hLeOneOfLeTop : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (hTopApprox.le_one m μ)
  have hSumSelfEq : crossEnergy sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      crossEnergy sc.n p (p + (1 - lam) • g) + crossEnergy sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    PrimePowerApproximation.BoxSumLinearity.log_inner_add_left sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (PrimePowerApproximation.BoxSumLinearity.integrableOn_weight_product_div sp.1 hSumSupport.1 (hLeOneOfLeTop p hpLeTop) (hLeOneOfLeTop _ hat) (hsupp p hpLeTop))
      (PrimePowerApproximation.BoxSumLinearity.integrableOn_weight_product_div hScaledGSupport.1 hSumSupport.1 (hLeOneOfLeTop _ hct) (hLeOneOfLeTop _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h] at h1
    simp at h1
  have hw := sc.bounded2 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have hSumSelfLeTRpow : crossEnergy sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (crossEnergy_le_log_Y hSumSupport.1 (hLeOneOfLeTop _ hat) hOneLeY fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.norm_sq_eq_weighted_step_sum Z hZNondegenerate)
  have hNPos7 := normOf_nonneg (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hOneDivTLeOne : 1 / sc.T ≤ 1 := (div_le_one hTPos4).2 hOneLeT5
  have hNormZetaLeTwoTRpow : norm2 (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, hSumSelfLeTRpow, hOneDivTLeOne, hs1, hNPos7]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (by positivity)).trans H.qq
  have hqPrimeLeQ : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT5)).trans hq
  have hqCastLeQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT5)).trans hqLeQ
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := PrimePowerApproximation.dist_shift_box_le_level_two (a := p) (θ := lam) H.hPLeLam H.lam_le_one hqLeQ hQUpper9 hT hpApprox hQLeQTwo hQTwoUpper witnessQTwo hChiSpec
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log hqPrimePos (hqPrimeLeQ.trans hqCastLeQ)).trans hQUpper9)
    hZNondegenerate hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have hValLeQPrime : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hValLeQPrime (by positivity)
        _ ≤ (q : ℝ) := hq)
  have hShiftEqSub : shift2 Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [shift2, sub_eq_add_neg]
  rw [hShiftEqSub] at hshift
  have h1 := PrimePowerApproximation.gram_regular_near_crossEnergy hqLeQ hQUpper9 hT hpApprox hSumApprox witnessQ hApproxFamilySpec hChiSpec hζ hZNondegenerate
  have hsum := mixed_approx_dist_le H hζ₁ hζ₂ hChiSpec hApproxASpec hTileAux hIndep
  have hF0 : pairing2 (ζ.Y Z) (partitionValue w.A.toEquivariantModel X') = 0 :=
    LowerBound3.gram_partition_eq_zero_of_indep hI hX'.1 (ζ.mean Z hZNondegenerate) (ζ.fix Z hZNondegenerate)
  have hScaledGApproxLower : crossEnergy sc.n ((1 - lam) • g) (p + (1 - lam) • g) - PrimePowerApproximation.lowDigitSum sc 2 ≤
      pairing2 (approxA.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ tile.Y X') (ζ.Y Z) :=
    crossEnergy_sub_le_gram2 H hApproxASpec hTileAux hSumSupport ta hat hζ hIndep
  set l := ζ.Y Z with hl
  set F := partitionValue w.A.toEquivariantModel X' with hF
  set shiftedZ : SampleDomain → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hEigen2
  set e := chi.Y shiftedZ ⊞₂ lam • F with he
  set e' := chi.Y Z ⊞₂ lam • F with hOneLeE4
  set f := approxA.Y shiftedZ ⊞₂ tile.Y X' with hf
  set combinedPoint := (ζ₁.Y shiftedZ ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist l combinedPoint (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum hNPos7))).1
  have L2 := AuxiliaryTheory.MetricCone.inner_box_left_of_compatible l e f
  have hGramShiftLower := (abs_le.mp ((AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist l e e').trans (mul_le_mul_of_nonneg_left hshift hNPos7))).1
  have hGramAddBound := AuxiliaryTheory.MetricCone.inner_box_left_of_compatible l (chi.Y Z) (lam • F)
  have hGramScaledFZero : pairing2 l (lam • F) = 0 := by rw [AuxiliaryTheory.MetricCone.inner_smul_right2, hF0, mul_zero]
  have hGramLFComm : pairing2 l f = pairing2 f l := AuxiliaryTheory.MetricCone.inner_comm l f
  have hGramChiComm : pairing2 l (chi.Y Z) = pairing2 (chi.Y Z) l := AuxiliaryTheory.MetricCone.inner_comm _ _
  have hDiffLower := (abs_le.mp h1).1
  have hnum := LowerBound3.error_budget_le_lowDigitSum hT hNPos7 hNormZetaLeTwoTRpow
  have hpos : 0 ≤ norm2 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have hNormErrorExpand : norm2 l * (4 * PrimePowerApproximation.lowDigitSum sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      norm2 l * (3 * PrimePowerApproximation.lowDigitSum sc 2) + norm2 l * PrimePowerApproximation.lowDigitSum sc 2 + norm2 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [AuxiliaryTheory.MetricCone.inner_comm]
  have hGramDiffLower : -(norm2 l * (3 * PrimePowerApproximation.lowDigitSum sc 2)) ≤ pairing2 l combinedPoint - pairing2 l (e ⊞₂ f) := L1
  have hGramSumLeGramAdd : pairing2 l e + pairing2 l f ≤ pairing2 l (e ⊞₂ f) := L2
  have A1 : pairing2 l e + pairing2 l f - norm2 l * (3 * PrimePowerApproximation.lowDigitSum sc 2) ≤ pairing2 l combinedPoint := by linarith [hGramDiffLower, hGramSumLeGramAdd]
  have A2 : pairing2 l (chi.Y Z) - norm2 l * PrimePowerApproximation.lowDigitSum sc 2 ≤ pairing2 l e := by linarith [hGramShiftLower, hGramAddBound, hGramScaledFZero]
  have hGramChiLower : crossEnergy sc.n p (p + (1 - lam) • g) - PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 100 ≤ pairing2 l (chi.Y Z) := by linarith [hGramChiComm, hDiffLower]
  have hGramFLower : crossEnergy sc.n ((1 - lam) • g) (p + (1 - lam) • g) - PrimePowerApproximation.lowDigitSum sc 2 ≤ pairing2 l f := by linarith [hGramLFComm, hScaledGApproxLower]
  have hNormLSqUpper : norm2 l ^ 2 ≤ crossEnergy sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, hGramChiLower, hGramFLower, hNormLSqUpper, hSumSelfEq, hnum, hpos, hNormErrorExpand]

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
