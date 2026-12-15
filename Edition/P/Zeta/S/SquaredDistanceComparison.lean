/- Reading edition
Proves a Pythagorean split for sums of independent fixed vectors, evaluates cross-energy
against constant profiles, and compares squared distances between paired and shifted
approximants up to a small error.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.R.RegularGramCrossEnergy
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.I.IndependentSumGram
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep.Comparison7

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem dist_sq_split_of_indep {Γ Δ : Type} {X : SampleDomain → Γ} {V : SampleDomain → Δ} (hIndepXV : Indep X V) {x x' y y' : w.A.M.F}
    (hx : Invariant2 X x) (hx0 : x.mean2 = 0) (hx' : Invariant2 X x') (hXPrimeMomentZero : x'.mean2 = 0) (hy : Invariant2 V y) (hy' : Invariant2 V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : mutuallyIndep (fun _ : Unit => X) := by
    refine ⟨fun _ => hIndepXV.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    hIndepXV.mono (fun ω ω' e => by simp [e]) (Locality.factors_through_self V)
  obtain ⟨-, hd, -, -⟩ := indep_sum_with_extra_factor (W := w.A.toEquivariantModel) hF hI (fun _ => tangent_realization_stabilizer_slice w.A X)
    (fun _ z hz => ⟨polar_of_firstMoment_eq_zero hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', hXPrimeMomentZero⟩) hy hy'
  simpa [coneSum, MetricCone2.box_zero] using hd

theorem is_decreasing_profile_smul5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem is_decreasing_profile_add3 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, hDistALe, az⟩ := ha
  obtain ⟨bm, ⟨B, hB⟩, hDistBLe, hBZero⟩ := hb
  refine ⟨fun m => (am m).add (bm m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hDistALe m μ) (hDistBLe m μ), fun m hm => ?_⟩
  simp [az m hm, hBZero m hm]

theorem is_band_constant_smul2 {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (h : inducedMap.IsBandConstant a) (t : ℝ≥0) : inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem is_band_constant_add {inducedMap : ExtendedGridPoint} {a b : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (hb : inducedMap.IsBandConstant b) :
    inducedMap.IsBandConstant (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem crossEnergy_eq_of_constant {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : crossEnergy n p b = lam * totalWeight5 n b := by
  unfold crossEnergy totalWeight5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have hCoeffBound15 : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [hCoeffBound15, mul_div_assoc]

theorem exists_large_modulus_with_log_bounds {q : ℕ} [NeZero q] (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hBalance6 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hqLeExp : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hTwoLeT : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hExpPos : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hExpLeMax : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have hQMulTPowLeMax : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have hLogMaxLe : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have hLogTNonneg5 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos hTPos4 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at hExpLeMax hQMulTPowLeMax hLogMaxLe
  have hMPos : 0 < M := lt_of_lt_of_le hExpPos hExpLeMax
  have hMLeCeil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hCeilLtAddOne : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one hMPos.le
  have hQPos9 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le hMPos hMLeCeil
  refine ⟨⌈M⌉₊, by exact_mod_cast hQPos9, hQMulTPowLeMax.trans hMLeCeil, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log hExpPos (hExpLeMax.trans hMLeCeil)
  · have hOneLeExp : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hTPos4.le _)
    have hM1 : 1 ≤ M := hOneLeExp.trans hExpLeMax
    have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
    have hLogTNonneg5 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have hCeilLeTwoMul : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hQPos9 hCeilLeTwoMul
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hMPos.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := hBalance6

theorem small_error_le_power (hT : PrimePowerApproximation.isAdmissible2 sc) :
    10 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := ZetaTheory.PrimePowerApproximation.ShiftLevelOne.thirty_two_div_T_le_level_one hT
  have h12 : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have he1 : PrimePowerApproximation.lowDigitSum sc 2 ≤ 1 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hPowerLowerBound : 10 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : PrimePowerApproximation.lowDigitSum sc 2 ^ 2 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by nlinarith
  nlinarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep.Comparison7

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_sq_compare_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {pFamily : CellStableFamily w sc q p} {scaledGPrimeAtQ : CellStableFamily w sc q ((1 - lam) • g')} {scaledGPrimeModulus : CellStableFamily w sc q' ((1 - lam) • g)}
    {scaledGPrimeAtQPrime : CellStableFamily w sc q' ((1 - lam) • g')} {scaledGAtQ : CellStableFamily w sc q ((1 - lam) • g)}
    (hPFamilyCondition : PrimePowerApproximation.CellApproximationBounds pFamily) (hScaledGPrimeCondition : PrimePowerApproximation.CellApproximationBounds scaledGPrimeAtQ) (hScaledGAtQPrime : PrimePowerApproximation.CellApproximationBounds scaledGPrimeModulus) (hScaledGPrimeAtQPrime : PrimePowerApproximation.CellApproximationBounds scaledGPrimeAtQPrime) (hScaledGCondition : PrimePowerApproximation.CellApproximationBounds scaledGAtQ)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (pFamily.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • partitionValue w.A.toEquivariantModel X') (scaledGPrimeAtQ.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ scaledGPrimeModulus.Y X') ^ 2 ≤
      dist (pFamily.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X') (scaledGPrimeAtQPrime.Y X' ⊞₂ scaledGAtQ.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 := by
  obtain ⟨hZNondeg, hXPrimeNondeg, hIndepZXPrime⟩ := nondegenerate_pair_iff.1 hIndep
  obtain ⟨hYNondeg, hYX⟩ := Indep.shearMatrix hZNondeg hIndepZXPrime (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : SampleDomain → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hYDef
  have hNondegY2 : Uniform2 Y := hYNondeg
  have hIndepYXPrime : Indep Y X' := hYX
  have hScaledPartition := ZetaTheory.StructuralData.scaledPartition_fixed (w := w) lam X' hXPrimeNondeg
  have h1 := Comparison7.dist_sq_split_of_indep hIndepYXPrime (pFamily.fix _ hNondegY2) (pFamily.mean _ hNondegY2) (scaledGPrimeAtQ.fix _ hNondegY2) (scaledGPrimeAtQ.mean _ hNondegY2)
    hScaledPartition (scaledGPrimeModulus.fix X' hXPrimeNondeg)
  rw [MetricCone2.box_comm (scaledGPrimeAtQPrime.Y X') (scaledGAtQ.Y Z)]
  have h2 := Comparison7.dist_sq_split_of_indep hIndepZXPrime (pFamily.fix Z hZNondeg) (pFamily.mean Z hZNondeg) (scaledGAtQ.fix Z hZNondeg) (scaledGAtQ.mean Z hZNondeg)
    hScaledPartition (scaledGPrimeAtQPrime.fix X' hXPrimeNondeg)
  rw [h1, h2]
  have e1 : dist (pFamily.Y Y) (scaledGPrimeAtQ.Y Y) ^ 2 = norm2 (pFamily.Y Y) ^ 2 + norm2 (scaledGPrimeAtQ.Y Y) ^ 2 - 2 * pairing2 (pFamily.Y Y) (scaledGPrimeAtQ.Y Y) := by
    unfold pairing2; ring
  have e2 : dist (lam • partitionValue w.A.toEquivariantModel X') (scaledGPrimeModulus.Y X') ^ 2 = norm2 (lam • partitionValue w.A.toEquivariantModel X') ^ 2 +
      norm2 (scaledGPrimeModulus.Y X') ^ 2 - 2 * (lam * pairing2 (scaledGPrimeModulus.Y X') (partitionValue w.A.toEquivariantModel X')) := by
    rw [MetricCone2.inner_comm (scaledGPrimeModulus.Y X'), ← MetricCone2.inner_smul_left2]
    unfold pairing2; ring
  have hChiDistSqEq : dist (pFamily.Y Z) (scaledGAtQ.Y Z) ^ 2 = norm2 (pFamily.Y Z) ^ 2 + norm2 (scaledGAtQ.Y Z) ^ 2 - 2 * pairing2 (pFamily.Y Z) (scaledGAtQ.Y Z) := by
    unfold pairing2; ring
  have hPartitionDistSqEq : dist (lam • partitionValue w.A.toEquivariantModel X') (scaledGPrimeAtQPrime.Y X') ^ 2 = norm2 (lam • partitionValue w.A.toEquivariantModel X') ^ 2 +
      norm2 (scaledGPrimeAtQPrime.Y X') ^ 2 - 2 * (lam * pairing2 (scaledGPrimeAtQPrime.Y X') (partitionValue w.A.toEquivariantModel X')) := by
    rw [MetricCone2.inner_comm (scaledGPrimeAtQPrime.Y X'), ← MetricCone2.inner_smul_left2]
    unfold pairing2; ring
  rw [e1, e2, hChiDistSqEq, hPartitionDistSqEq]
  obtain ⟨hBaseSpec, hsg, hBaseAux, -⟩ := H.toBoundedStep
  obtain ⟨htp, hTagSpec, hScaleHyp, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) zero_le
  have hCoeffBound15 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have hScaledFirst := Comparison7.is_decreasing_profile_smul5 hBaseAux (1 - lam)
  have hScaledG := Comparison7.is_decreasing_profile_smul5 hsg (1 - lam)
  have hScaledAux := Comparison7.is_band_constant_smul2 hScaleHyp (1 - lam)
  have hScaledTag := Comparison7.is_band_constant_smul2 hTagSpec (1 - lam)
  obtain ⟨Q, hQPos9, hSmallQLeQ, hLogQ, hQLe⟩ := Comparison7.exists_large_modulus_with_log_bounds H.prime_power_scale_of_bounds H.width_params_exist H.log_q_le
  haveI : NeZero Q := ⟨hQPos9.ne'⟩
  obtain ⟨baseWitness⟩ := (H.exists_good_modulus p hBaseSpec htp hCoeffBound15).1 Q hLogQ hQLe
  obtain ⟨scaledWitness⟩ := (H.exists_good_modulus _ hScaledFirst hScaledAux hc').1 Q hLogQ hQLe
  obtain ⟨tagWitness⟩ := (H.exists_good_modulus _ hScaledG hScaledTag (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q hLogQ hQLe
  have hHalfBaseSum := Comparison7.is_decreasing_profile_smul5 (Comparison7.is_decreasing_profile_add3 hBaseSpec hScaledFirst) (1 / 2)
  have tm' := Comparison7.is_band_constant_smul2 (Comparison7.is_band_constant_add htp hScaledAux) (1 / 2)
  have hHalfTagSum := Comparison7.is_decreasing_profile_smul5 (Comparison7.is_decreasing_profile_add3 hBaseSpec hScaledG) (1 / 2)
  have tm := Comparison7.is_band_constant_smul2 (Comparison7.is_band_constant_add htp hScaledTag) (1 / 2)
  obtain ⟨hQWitness2⟩ := (H.exists_good_modulus _ hHalfBaseSum tm' hm').1 Q hLogQ hQLe
  obtain ⟨midpointWitness⟩ := (H.exists_good_modulus _ hHalfTagSum tm hm).1 Q hLogQ hQLe
  obtain ⟨hFirstSpec, hSecondSpec⟩ := (H.exists_good_modulus _ hHalfBaseSum tm' hm').2.1
  obtain ⟨hLower, hUpper⟩ := (H.exists_good_modulus _ hHalfTagSum tm hm).2.1
  have hLogQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hQLe
  have c1 := PrimePowerApproximation.gram_regular_near_crossEnergy hSmallQLeQ hLogQLeTRoot H.prime_power_scale_of_bounds baseWitness scaledWitness hQWitness2 hSecondSpec hPFamilyCondition hScaledGPrimeCondition hNondegY2
  have c2 := PrimePowerApproximation.gram_regular_near_crossEnergy hSmallQLeQ hLogQLeTRoot H.prime_power_scale_of_bounds baseWitness tagWitness midpointWitness hUpper hPFamilyCondition hScaledGCondition hZNondeg
  have g1 : crossEnergy sc.n p ((1 - lam) • g') = lam * totalWeight5 sc.n ((1 - lam) • g') :=
    Comparison7.crossEnergy_eq_of_constant fun j μ h => H.eq_lam_of_ne_zero j μ fun h0 => h (by simp [h0])
  have g2 : crossEnergy sc.n p ((1 - lam) • g) = lam * totalWeight5 sc.n ((1 - lam) • g) :=
    Comparison7.crossEnergy_eq_of_constant fun j μ h => H.eq_lam_of_ne_zero j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.hGLeGPrime j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := hPFamilyCondition.norm_sq_eq_weighted_step_sum _ hNondegY2
  have hWeightedZ := hPFamilyCondition.norm_sq_eq_weighted_step_sum Z hZNondeg
  have hWeightedY := hScaledGPrimeCondition.norm_sq_eq_weighted_step_sum _ hNondegY2
  have hApproxWeightedX := hScaledGPrimeAtQPrime.norm_sq_eq_weighted_step_sum X' hXPrimeNondeg
  have hTileWeightedX := hScaledGAtQPrime.norm_sq_eq_weighted_step_sum X' hXPrimeNondeg
  have hNormWeightedZ := hScaledGCondition.norm_sq_eq_weighted_step_sum Z hZNondeg
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) H.prime_power_scale_of_bounds.1
  have hLamNonneg : (0 : ℝ) ≤ lam := lam.2
  have hLamLeOne : (lam : ℝ) ≤ 1 := by exact_mod_cast H.lam_le_one
  have hLamScaleClose : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg hLamNonneg]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul hLamLeOne h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := hLamScaleClose _ _ (hScaledGAtQPrime.hGramClose X' hXPrimeNondeg)
  have p2 := hLamScaleClose _ _ (hScaledGPrimeAtQPrime.hGramClose X' hXPrimeNondeg)
  have hb := Comparison7.small_error_le_power H.prime_power_scale_of_bounds
  have hPowerLowerBound : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [hPowerLowerBound] at hb
  rw [abs_le] at n1 hWeightedZ hWeightedY hApproxWeightedX hTileWeightedX hNormWeightedZ c1 c2 p1 p2
  linarith [n1.1, n1.2, hWeightedZ.1, hWeightedZ.2, hWeightedY.1, hWeightedY.2, hApproxWeightedX.1, hApproxWeightedX.2, hTileWeightedX.1, hTileWeightedX.2, hNormWeightedZ.1, hNormWeightedZ.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
