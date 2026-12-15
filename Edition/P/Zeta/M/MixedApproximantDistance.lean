/- Reading edition
Proves that sums and scalings of band-constant profiles stay band-constant, and bounds the
distance between a mixed approximant and its assembled counterpart by three times a low
digit sum.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.A.AdditivityOfApproximants
public import P.Zeta.R.RegularScalingApprox
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace MixedApprox

theorem isDecreasingProfile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hgPrimeBound2, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (hgPrimeBound2 j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem isDecreasingProfile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem isBandConstant_add2 {inducedMap : ExtendedGridPoint} {a b : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (hb : inducedMap.IsBandConstant b) :
    inducedMap.IsBandConstant (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem isBandConstant_smul {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (t : ℝ≥0) :
    inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem half_smul_add_le_of_le {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem parameter_bounds (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hPowerLowerBound : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (hPowerLowerBound.trans H.prime_power_scale_of_bounds.1)
  have hTPos4 : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have hqNeZero : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have hLogMBound : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul hqNeZero (pow_pos hTPos4 10).ne', Real.log_pow]; push_cast; linarith [H.log_q_le]
      · rw [hM, h, Real.log_exp]; linarith
    have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.width_params_exist]

end MixedApprox

open MixedApprox

theorem mixed_approx_dist_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {ζ₁ : CellStableFamily w sc q (p + (1 - lam) • g')} {ζ₂ : CellStableFamily w sc q' g} {approxBase : CellStableFamily w sc q p}
    {approxQ : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrime : CellStableFamily w sc q' ((1 - lam) • g)}
    (hζ₁ : PrimePowerApproximation.CellApproximationBounds ζ₁) (hζ₂ : PrimePowerApproximation.CellApproximationBounds ζ₂) (hApproxBase4 : PrimePowerApproximation.CellApproximationBounds approxBase) (hApproxQ : PrimePowerApproximation.CellApproximationBounds approxQ) (hApproxQPrime : PrimePowerApproximation.CellApproximationBounds approxQPrime)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • partitionValue w.A.toEquivariantModel X')
      ((approxBase.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • partitionValue w.A.toEquivariantModel X') ⊞₂ (approxQ.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrime.Y X')) ≤
      3 * PrimePowerApproximation.lowDigitSum sc 2 := by
  classical
  have hZNondegenerate : Uniform2 Z := Locality.nondegenerate_fst_of_pair hIndep
  have hX' : Uniform2 X' := Locality.nondegenerate_snd_of_pair hIndep
  have hIndepZX : Indep Z X' := ((nondegenerate_pair_iff).1 hIndep).2.2
  obtain ⟨hIndepY, hYX⟩ := Indep.shearMatrix hZNondegenerate hIndepZX (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change Uniform2 (fun o => Z o - ((X' o).val : ZMod q)) at hIndepY
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : SampleDomain → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toEquivariantModel with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, hQNonneg, hqLeQ, hLogQ, hQLe⟩ := parameter_bounds H
  haveI : NeZero Q := ⟨hQNonneg.ne'⟩
  have hPowerLowerBound : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (hPowerLowerBound.trans H.prime_power_scale_of_bounds.1)
  have hqTPowLeQ : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ hOneLeT)) hqLeQ)
  obtain ⟨sp, sg, hSup, -⟩ := H.toBoundedStep
  obtain ⟨tile, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have hgPrimeLeTop : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.hGPrimeBinary j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.eq_lam_of_ne_zero j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.lam_le_one] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.hGLeGPrime j μ).trans (hgPrimeLeTop j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, ZeroEstimates.IsDecreasingProfile sc.n a → inducedMap.IsBandConstant a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.VanishingWeights sc Q a) ∧ (∃ ζ : CellStableFamily w sc q a, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q' a, PrimePowerApproximation.CellApproximationBounds ζ) :=
    fun a tileIdx ta ha => ⟨(H.exists_good_modulus a tileIdx ta ha).1 Q hLogQ hQLe, (H.exists_good_modulus a tileIdx ta ha).2.1, (H.exists_good_modulus a tileIdx ta ha).2.2⟩
  have hSpScaled := isDecreasingProfile_add sp (isDecreasingProfile_smul3 hSup (1 - lam))
  have hTileScaled := isBandConstant_add2 tile (isBandConstant_smul tg' (1 - lam))
  have hSupP := sup p sp tile hp
  have hSupScaledPrime := sup _ (isDecreasingProfile_smul3 hSup (1 - lam)) (isBandConstant_smul tg' (1 - lam)) hf
  have hSupU := sup _ hSpScaled hTileScaled hu
  have hSupScaledP := sup _ (isDecreasingProfile_smul3 hSpScaled _) (isBandConstant_smul hTileScaled _) (half_smul_add_le_of_le hp hf)
  have hSupScaledSum := sup _ (isDecreasingProfile_smul3 (isDecreasingProfile_add hSpScaled sp) _) (isBandConstant_smul (isBandConstant_add2 hTileScaled tile) _) (half_smul_add_le_of_le hu hp)
  have S_2 := sup _ (isDecreasingProfile_smul3 (isDecreasingProfile_add hSpScaled (isDecreasingProfile_smul3 hSup (1 - lam))) _)
    (isBandConstant_smul (isBandConstant_add2 hTileScaled (isBandConstant_smul tg' (1 - lam))) _) (half_smul_add_le_of_le hu hf)
  have hSupG := sup g sg tg hgtop
  have hSupScaledG := sup _ (isDecreasingProfile_smul3 sg (1 - lam)) (isBandConstant_smul tg (1 - lam)) hcg
  have hSupMixedG := sup _ (isDecreasingProfile_smul3 (isDecreasingProfile_add sg (isDecreasingProfile_smul3 sg (1 - lam))) _)
    (isBandConstant_smul (isBandConstant_add2 tg (isBandConstant_smul tg (1 - lam))) _) (half_smul_add_le_of_le hgtop hcg)
  have hA := PrimePowerApproximation.add_approx_sum_of_approximants hqLeQ hQLe H.prime_power_scale_of_bounds hSupP.1.some hSupScaledPrime.1.some hSupU.1.some hSupScaledP.1.some hSupScaledP.2.1.choose_spec
    hSupScaledSum.1.some hSupScaledSum.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec hApproxBase4 hApproxQ hζ₁ Y hIndepY
  change dist (approxBase.Y Y ⊞₂ approxQ.Y Y) (ζ₁.Y Y) ≤ PrimePowerApproximation.lowDigitSum sc 2 at hA
  have hS := PrimePowerApproximation.smul_regular_approx (1 - lam) hqTPowLeQ hQLe H.prime_power_scale_of_bounds hSupG.1.some hSupScaledG.1.some hSupMixedG.1.some hSupMixedG.2.2.choose_spec hζ₂ hApproxQPrime X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (approxQPrime.Y X') ≤ _ at hS
  have hChiMeanZero : (approxBase.Y Y).mean2 = 0 := approxBase.mean Y hIndepY
  have hApproxMeanZero : (approxQ.Y Y).mean2 = 0 := approxQ.mean Y hIndepY
  have hSumMeanZero : (approxBase.Y Y ⊞₂ approxQ.Y Y).mean2 = 0 := by rw [Filtration2.degree_box, hChiMeanZero, hApproxMeanZero, add_zero]
  have fa : Invariant2 Y (approxBase.Y Y) := approxBase.fix Y hIndepY
  have fb : Invariant2 Y (approxQ.Y Y) := approxQ.fix Y hIndepY
  have hFixY : Invariant2 X' (approxQPrime.Y X') := approxQPrime.fix X' hX'
  have mF : (lam • partitionValue W X').mean2 = 0 := ZetaTheory.StructuralData.scaledPartition_mean_zero lam X' hX'
  have hScaledFix : Invariant2 X' (lam • partitionValue W X') := EquivariantPartitions.fixed_smul (partitionElement_fixedByStabilizer hX'.1) lam
  have e1 := (indep_product_formulas (W := W) hYX (polar_of_firstMoment_eq_zero hChiMeanZero) (polar_of_firstMoment_eq_zero hApproxMeanZero) (polar_of_firstMoment_eq_zero hSumMeanZero) fa fb hScaledFix hFixY).2.2
  have e2 := (dist_box_and_assoc_of_indep (W := W) hYX (polar_of_firstMoment_eq_zero hSumMeanZero) (EquivariantPartitions.fixed_box fa fb) hFixY hScaledFix).2
  have key : (approxBase.Y Y ⊞₂ lam • partitionValue W X') ⊞₂ (approxQ.Y Y ⊞₂ approxQPrime.Y X') =
      ((approxBase.Y Y ⊞₂ approxQ.Y Y) ⊞₂ approxQPrime.Y X') ⊞₂ lam • partitionValue W X' := by
    rw [e1, box_comm (lam • partitionValue W X') (approxQPrime.Y X'), e2]
  rw [key]
  have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := Real.rpow_nonneg hTPos4 _
  have hOneSubLamLe : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((approxBase.Y Y ⊞₂ approxQ.Y Y) ⊞₂ approxQPrime.Y X') := EquivariantPartitions.dist_box_le_left _ _ _
    _ ≤ dist (ζ₁.Y Y) (approxBase.Y Y ⊞₂ approxQ.Y Y) + dist ((1 - lam) • ζ₂.Y X') (approxQPrime.Y X') := dist_box_eq_of_compatible _ _ _ _
    _ ≤ PrimePowerApproximation.lowDigitSum sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * PrimePowerApproximation.lowDigitSum sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * PrimePowerApproximation.lowDigitSum sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hOneSubLamLe) he0]

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
