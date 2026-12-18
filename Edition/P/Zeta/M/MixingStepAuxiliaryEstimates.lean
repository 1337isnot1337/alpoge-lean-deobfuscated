/- Reading edition
Collects auxiliary estimates for the mixing step, including log lower bounds, scale existence,
cross-energy bounds, partition reflection invariance, orthogonality from independence, and squared
distance bounds for doubled approximants. Warnings: `hqLeExp` bounds `Real.log q`, not `q` by an
exponential. `hZNondegenerate`, `hForNondegeneratePair`, and `nondegenerate_shift_split` state
`Uniform2` uniformity, not nondegeneracy.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.C.CrossEnergyGramLowerBound
public import P.Zeta.R.ReflectionInvarianceOfApproximant
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.M.ModulusChangeForApproximants
public import P.Zeta.I.IndependentFixedBoxAssociativity
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

namespace MixingAux

theorem isDecreasingProfile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem is_band_constant_smul {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (t : ℝ≥0) :
    inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem one_le_log_of_hundred_le {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_scale_above_modulus {T : ℝ} (hT : 100 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hqLeExp : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have hTPos4 : 0 < T := by linarith
  have hL := one_le_log_of_hundred_le hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hLoNonneg : 0 ≤ lo := Real.rpow_nonneg hTPos4.le _
  have hOneLeExpLo : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeExpLo hOneLeTPowTen
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilLtAddOne : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hCeilPos : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast hCeilPos, ?_, ?_, ?_⟩
  · have hQCastPos : (0 : ℝ) < q := by exact_mod_cast hq
    have hQLeExpLo : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hQCastPos).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr hqLeExp
    exact (mul_le_mul_of_nonneg_right hQLeExpLo (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le hOneLeTPowTen)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have hTwoLeExp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hCeilLeMulExpOne : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have hLogExpProduct : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log hCeilPos hCeilLeMulExpOne
    linarith

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem crossEnergy_self_le_of_dominated (hT : PrimePowerApproximation.isAdmissible2 sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    crossEnergy sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lo_le_Y⟩
  exact (crossEnergy_le_log_Y ha h1 hOneLeY hs).trans hT.2.1

theorem partitionElement_neg_one_sub {r : ℕ} (Z : SampleDomain → ZMod r) :
    partitionValue w.A.toEquivariantModel (fun o => -1 - Z o) = partitionValue w.A.toEquivariantModel Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold partitionValue
  rw [hk]

theorem low_digit_sum_bounds (hT : PrimePowerApproximation.isAdmissible2 sc) :
    200 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 2 ∧ PrimePowerApproximation.lowDigitSum sc 2 ≤ 1 ∧
      20 * PrimePowerApproximation.lowDigitSum sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 3 ^ 2 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have hOneLeLogTen : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : PrimePowerApproximation.lowDigitSum sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.rpow_def_of_pos hTPos4]
    norm_num
  have hScaleThreeEqExp : PrimePowerApproximation.lowDigitSum sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.rpow_def_of_pos hTPos4]
    norm_num
  have hTRpowEqExp : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos hTPos4 _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log hTPos4]
    ring
  rw [e2, hScaleThreeEqExp, hTRpowEqExp, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end MixingAux

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace MixingAux

theorem scaled_gPrime_le_top (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem scaled_g_le_top (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (scaled_gPrime_le_top H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) (by positivity)

theorem nondegenerate_shift_split {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    Uniform2 (fun o => Z o - ((X' o).val : ZMod q)) ∧ Uniform2 X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : Uniform2 fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv e) (fun o => (Z o, X' o)) hIndep
  exact ⟨Uniform2.toPaired (E' := X') hU, Uniform2.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, Uniform2.linear_independent_of_cover hU⟩

theorem gram_eq_zero_of_indep3 {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : CellStableFamily w sc r a) (ζ' : CellStableFamily w sc r' b) {U : SampleDomain → ZMod r} {V : SampleDomain → ZMod r'}
    (hU : Uniform2 U) (hV : Uniform2 V) (hI : Indep U V) : pairing2 (ζ.Y U) (ζ'.Y V) = 0 :=
  ZetaTheory.PrimePowerApproximation.ProductInterpolation.gram_eq_zero_of_indep_of_in_fixed_polar hI (polar_of_firstMoment_eq_zero (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem dist_sum_double_sq_le {approxQGPrime : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrimeG : CellStableFamily w sc q' ((1 - lam) • g)}
    (hApproxQGPrime : PrimePowerApproximation.CellApproximationBounds approxQGPrime) (hApproxQPrimeG : PrimePowerApproximation.CellApproximationBounds approxQPrimeG)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X')
        ((2 : ℝ≥0) • approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') + crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := nondegenerate_shift_split hIndep
  have h0 := gram_eq_zero_of_indep3 approxQGPrime approxQPrimeG hY hX' hI
  have hYNormSqUpper := (abs_le.mp (hApproxQGPrime.norm_sq_eq_weighted_step_sum _ hY)).2
  have hXPrimeNormSqUpper := (abs_le.mp (hApproxQPrimeG.norm_sq_eq_weighted_step_sum _ hX')).2
  have key : dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X')
      ((2 : ℝ≥0) • approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      norm2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm2 (approxQPrimeG.Y X') ^ 2 := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm _ (approxQGPrime.Y _), MetricCone2.gram_box_self_right, h0]
    push_cast
    ring
  have hTwoDivTEq : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem dist_sum_double_approx_sq_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {approxQGPrime : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrimeG : CellStableFamily w sc q' ((1 - lam) • g)}
    {approxQG : CellStableFamily w sc q ((1 - lam) • g)} (hApproxQGPrime : PrimePowerApproximation.CellApproximationBounds approxQGPrime) (hApproxQPrimeG : PrimePowerApproximation.CellApproximationBounds approxQPrimeG) (hApproxQG : PrimePowerApproximation.CellApproximationBounds approxQG)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X') ((2 : ℝ≥0) • approxQG.Y Z) ^ 2 ≤
      crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') + crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * PrimePowerApproximation.lowDigitSum sc 2 := by
  obtain ⟨hY, hX', hI⟩ := nondegenerate_shift_split hIndep
  have hZNondegenerate : Uniform2 Z := Uniform2.toPaired (E' := X') hIndep
  have h0 := gram_eq_zero_of_indep3 approxQGPrime approxQPrimeG hY hX' hI
  have hYNormSqUpper := (abs_le.mp (hApproxQGPrime.norm_sq_eq_weighted_step_sum _ hY)).2
  have hXPrimeNormSqUpper := (abs_le.mp (hApproxQPrimeG.norm_sq_eq_weighted_step_sum _ hX')).2
  have ny := (abs_le.mp (hApproxQG.norm_sq_eq_weighted_step_sum _ hZNondegenerate)).2
  have hK := crossEnergy_sub_le_gram2 H hApproxQGPrime hApproxQPrimeG (isDecreasingProfile_smul3 H.toBoundedStep.2.1 _) (is_band_constant_smul H.tiles.2.1 _)
    (scaled_g_le_top H) hApproxQG hIndep
  have key : dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X') ((2 : ℝ≥0) • approxQG.Y Z) ^ 2 =
      norm2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm2 (approxQPrimeG.Y X') ^ 2 + 4 * norm2 (approxQG.Y Z) ^ 2 -
        4 * pairing2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X') (approxQG.Y Z) := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, h0]
    push_cast
    ring
  have hSixDivTEq : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem cut_out_shifted_dist_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.VanishingWeights sc Q ((1 - lam) • g'))
    {approxQGPrime : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrimeGPrime : CellStableFamily w sc q' ((1 - lam) • g')}
    (hApproxQGPrime : PrimePowerApproximation.CellApproximationBounds approxQGPrime) (hApproxQPrimeGPrime : PrimePowerApproximation.CellApproximationBounds approxQPrimeGPrime)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel 1 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X')) (approxQPrimeGPrime.Y X') ≤
      PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity)).trans H.qq
  set P : SampleDomain → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := hIndep.1
  obtain ⟨hY, hX', -⟩ := nondegenerate_shift_split hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  have hForNondegeneratePair : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V →
      Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (nondegenerate_shift_split (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : StructuralData w (ZMod q × ZMod q') := approxQGPrime.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hForNondegeneratePair
  let y' : StructuralData w (ZMod q × ZMod q') := TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced approxQPrimeGPrime.toStructuralData
  have hu : FixedByFiniteCoordStabilizer ((reweight 1 Prod.snd (reweight 1 Prod.fst y)).Y P) :=
    Invariant2.fixed_by_finite_coord_stabilizer ((reweight 1 Prod.snd (reweight 1 Prod.fst y)).fix P hIndep) hloc
  have hu' : FixedByFiniteCoordStabilizer ((reweight 1 Prod.snd (reweight 1 Prod.fst y')).Y P) :=
    Invariant2.fixed_by_finite_coord_stabilizer ((reweight 1 Prod.snd (reweight 1 Prod.fst y')).fix P hIndep) hloc
  have hsplit := regularize_Y_eq_of_split (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P hIndep hI (x := 0) (x' := approxQPrimeGPrime.Y X')
    (zero_fixedByStabilizer2 _) (approxQPrimeGPrime.fix X' hX') zero_firstMoment (approxQPrimeGPrime.mean X' hX') (by rw [AuxiliaryTheory.MetricCone.zero_box]; rfl)
  have hR : cut2 w.A.toEquivariantModel 1 (approxQPrimeGPrime.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') = approxQPrimeGPrime.Y X' := hsplit
  rw [← hR]
  have hneg := dist_reflect_le H.prime_power_scale_of_bounds hQ hLogQBound4 J hApproxQGPrime hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hShiftedPairUniform : Uniform2 fun o => (-1 - Z o, X' o) := nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv e0) P hIndep
  have hc := PrimePowerApproximation.dist_coarsen_modulus_le hq4 hQ hLogQBound4 H.prime_power_scale_of_bounds J hApproxQGPrime hApproxQPrimeGPrime hShiftedPairUniform
  rw [partitionElement_neg_one_sub] at hc
  have hShiftedSumEq : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [hShiftedSumEq] at hc
  calc _ ≤ dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂
          (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X')
        (approxQPrimeGPrime.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') :=
        dist_weight_cut_le hu hu' 1
    _ ≤ dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z)
        (approxQPrimeGPrime.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z) := EquivariantPartitions.dist_box_le_left _ _ _
    _ ≤ dist (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z)
          (approxQGPrime.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z) +
        dist (approxQGPrime.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z)
          (approxQPrimeGPrime.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + PrimePowerApproximation.lowDigitSum sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (EquivariantPartitions.dist_box_le_left _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end MixingAux

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
