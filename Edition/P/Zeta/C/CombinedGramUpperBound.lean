/- Reading edition
Combines closure lemmas, a half-sum bound, scale existence, Gram splitting for independent
fixed vectors, and box-sum rearrangement to bound the Gram pairing of a combined
approximant against centered fixed vectors.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.A.AdditivityOfApproximants
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem isDecreasingProfile_add_aux {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n (a + b) := by
  obtain ⟨hMa, ⟨A, hA⟩, haSpec5, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, hbSpec3, hzb⟩ := hb
  refine ⟨fun j => (hMa j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (haSpec5 j μ) (hbSpec3 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem isDecreasingProfile_smul_aux {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem isBandConstant_add_aux {a b : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (hb : inducedMap.IsBandConstant b) :
    inducedMap.IsBandConstant (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem isBandConstant_smul_aux {a : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (t : ℝ≥0) :
    inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem half_sum_le_of_le {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem exists_scale_in_log_window {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have hLogMLe : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem finsetBoxSum_unit (u : w.A.M.F) : coneSum Finset.univ (fun _ : Unit => u) = u := by
  unfold coneSum
  simp [box_zero]

private theorem gram_box_sum_split_of_indep {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hX' : Uniform2 X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ stabilizerSlice w.A X') (hc : c ∈ stabilizerSlice w.A X') (ha : Invariant2 Z a)
    (hd : Invariant2 Z d) : pairing2 (b ⊞₂ a) (c ⊞₂ d) = pairing2 b c + pairing2 a d := by
  have hF : mutuallyIndep (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := indep_sum_with_extra_factor (W := w.A.toEquivariantModel) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => tangent_realization_stabilizer_slice w.A X') (fun _ y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [finsetBoxSum_unit] using h


private theorem box_sum_rearrange {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hX' : Uniform2 X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (modelInst : B ∈ stabilizerSlice w.A X') (hCMem3 : C ∈ stabilizerSlice w.A X') (hAFix : Invariant2 Z A)
    (weightedDirectionalDerivative : Invariant2 Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ stabilizerSlice w.A X' := (tangent_realization_stabilizer_slice w.A X').box _ modelInst _ hCMem3
  have hADFix : Invariant2 Z (A ⊞₂ D) := EquivariantPartitions.fixed_box hAFix weightedDirectionalDerivative
  rw [box_comm A B]
  have hGramMixed : pairing2 (B ⊞₂ A) (C ⊞₂ D) = pairing2 B C + pairing2 A D := gram_box_sum_split_of_indep hX' hI modelInst hCMem3 hAFix weightedDirectionalDerivative
  have hGramSelfBA : pairing2 (B ⊞₂ A) (B ⊞₂ A) = pairing2 B B + pairing2 A A := gram_box_sum_split_of_indep hX' hI modelInst modelInst hAFix hAFix
  have hGramSelfCD : pairing2 (C ⊞₂ D) (C ⊞₂ D) = pairing2 C C + pairing2 D D := gram_box_sum_split_of_indep hX' hI hCMem3 hCMem3 weightedDirectionalDerivative weightedDirectionalDerivative
  have hGramSelfCombined : pairing2 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      pairing2 (B ⊞₂ C) (B ⊞₂ C) + pairing2 (A ⊞₂ D) (A ⊞₂ D) := gram_box_sum_split_of_indep hX' hI cN cN hADFix hADFix
  have hGramCombinedBA : pairing2 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = pairing2 (B ⊞₂ C) B + pairing2 (A ⊞₂ D) A :=
    gram_box_sum_split_of_indep hX' hI cN modelInst hADFix hAFix
  have hGramCombinedCD : pairing2 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = pairing2 (B ⊞₂ C) C + pairing2 (A ⊞₂ D) D :=
    gram_box_sum_split_of_indep hX' hI cN hCMem3 hADFix weightedDirectionalDerivative
  have hRT := MetricCone.inner_box_left_of_compatible ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := MetricCone.normOf_box_sq B C
  have hNormBoxADSq := MetricCone.normOf_box_sq A D
  have hNormBoxBACDSq := MetricCone.normOf_box_sq (B ⊞₂ A) (C ⊞₂ D)
  have hInnerBBoxBC := MetricCone.inner_box_left_of_compatible B B C
  have hInnerCBoxBC := MetricCone.inner_box_left_of_compatible C B C
  have hInnerABoxAD := MetricCone.inner_box_left_of_compatible A A D
  have hInnerDBoxAD := MetricCone.inner_box_left_of_compatible D A D
  have hInnerCommBoxBCB := MetricCone.inner_comm (B ⊞₂ C) B
  have hInnerCommBoxBCC := MetricCone.inner_comm (B ⊞₂ C) C
  have hInnerCommBoxADA := MetricCone.inner_comm (A ⊞₂ D) A
  have hInnerCommBoxADD := MetricCone.inner_comm (A ⊞₂ D) D
  have hInnerCommCB := MetricCone.inner_comm C B
  have hInnerCommDA := MetricCone.inner_comm D A
  have hInnerCommBoxes := MetricCone.inner_comm ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := MetricCone.inner_self (B ⊞₂ A)
  have s2 := MetricCone.inner_self (C ⊞₂ D)
  have hInnerSelfBoxBCAD := MetricCone.inner_self ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have hInnerSelfBoxBC := MetricCone.inner_self (B ⊞₂ C)
  have hInnerSelfBoxAD := MetricCone.inner_self (A ⊞₂ D)
  have hInnerSelfA := MetricCone.inner_self A
  have hInnerSelfB := MetricCone.inner_self B
  have hInnerSelfC := MetricCone.inner_self C
  have hInnerSelfD := MetricCone.inner_self D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem dist_sum_approx_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {modelP : CellStableFamily w sc q p} {modelG : CellStableFamily w sc q ((1 - lam) • g)} {ζ : CellStableFamily w sc q (p + (1 - lam) • g)}
    (hPAdm : PrimePowerApproximation.CellApproximationBounds modelP) (hGAdm : PrimePowerApproximation.CellApproximationBounds modelG) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) {Z : SampleDomain → ZMod q} (hDataZ : Uniform2 Z) :
    dist (modelP.Y Z ⊞₂ modelG.Y Z) (ζ.Y Z) ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.toBoundedStep
  obtain ⟨hTileP, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have rat_cast_single_one_apply := isDecreasingProfile_smul_aux sg (1 - lam)
  have hComplement := isBandConstant_smul_aux tg (1 - lam)
  have sum_sum_elim := isDecreasingProfile_add_aux sp rat_cast_single_one_apply
  have tsum := isBandConstant_add_aux hTileP hComplement
  have S0 := H.exists_good_modulus p sp hTileP hp
  have S1 := H.exists_good_modulus ((1 - lam) • g) rat_cast_single_one_apply hComplement (fun j μ => by simpa using hcg j μ)
  have hTileSum := H.exists_good_modulus (p + (1 - lam) • g) sum_sum_elim tsum (fun j μ => by simpa using key j μ)
  have hTileHalfSum := H.exists_good_modulus ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (isDecreasingProfile_smul_aux sum_sum_elim _)
    (isBandConstant_smul_aux tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_of_le (hp j μ) (hcg j μ))
  have hTileMidpointP := H.exists_good_modulus ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (isDecreasingProfile_smul_aux (isDecreasingProfile_add_aux sum_sum_elim sp) _) (isBandConstant_smul_aux (isBandConstant_add_aux tsum hTileP) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_of_le (key j μ) (hp j μ))
  have hTileMidpointScaledG := H.exists_good_modulus ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (isDecreasingProfile_smul_aux (isDecreasingProfile_add_aux sum_sum_elim rat_cast_single_one_apply) _) (isBandConstant_smul_aux (isBandConstant_add_aux tsum hComplement) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_of_le (key j μ) (hcg j μ))
  have hTwoLeTenPow : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans hTwoLeTenPow H.prime_power_scale_of_bounds.1
  obtain ⟨Q, hQPos, hQq, hLogQ, hQLe⟩ := exists_scale_in_log_window (q := q) hTwoLeT H.log_q_le H.width_params_exist
  haveI : NeZero Q := ⟨hQPos.ne'⟩
  obtain ⟨stepAB, hStepAB⟩ := hTileHalfSum.2.1
  obtain ⟨firstPlace, hFirstPlace⟩ := hTileMidpointP.2.1
  obtain ⟨stepABB, hStepABB⟩ := hTileMidpointScaledG.2.1
  have hPrimePowerApprox := ZetaTheory.PrimePowerApproximation.add_approx_sum_of_approximants hQq hQLe H.prime_power_scale_of_bounds (S0.1 Q hLogQ hQLe).some (S1.1 Q hLogQ hQLe).some
    (hTileSum.1 Q hLogQ hQLe).some (hTileHalfSum.1 Q hLogQ hQLe).some hStepAB (hTileMidpointP.1 Q hLogQ hQLe).some hFirstPlace
    (hTileMidpointScaledG.1 Q hLogQ hQLe).some hStepABB hPAdm hGAdm hζ
  exact hPrimePowerApprox Z hDataZ

theorem gram_combined_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {modelP : CellStableFamily w sc q p} {modelGPrime : CellStableFamily w sc q' ((1 - lam) • g')} {modelG : CellStableFamily w sc q ((1 - lam) • g)}
    {ζ : CellStableFamily w sc q (p + (1 - lam) • g)}
    (hPAdm : PrimePowerApproximation.CellApproximationBounds modelP) (hGPrimeAdm : PrimePowerApproximation.CellApproximationBounds modelGPrime) (hGAdm : PrimePowerApproximation.CellApproximationBounds modelG) (hζ : PrimePowerApproximation.CellApproximationBounds ζ)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, Invariant2 Z v → v.mean2 = 0 →
      pairing2 (modelP.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X' ⊞₂ (modelGPrime.Y X' ⊞₂ modelG.Y Z)) v ≤ pairing2 (ζ.Y Z) v + PrimePowerApproximation.lowDigitSum sc 2 * norm2 v := by
  classical
  intro v hV hvAux8
  have hDataZ : Uniform2 Z := Locality.nondegenerate_fst_of_pair hIndep
  have hX' : Uniform2 X' := Locality.nondegenerate_snd_of_pair hIndep
  have hI : Indep X' Z := (((nondegenerate_pair_iff).1 hIndep).2.2).symm
  set A := modelP.Y Z with hAEq5
  set B := lam • partitionValue w.A.toEquivariantModel X' with hSumEq17
  set C := modelGPrime.Y X' with hTensorRewrite
  set D := modelG.Y Z with hDDef
  have K := tangent_realization_stabilizer_slice w.A X'
  have modelInst : B ∈ stabilizerSlice w.A X' := ⟨EquivariantPartitions.fixed_smul (partitionElement_fixedByStabilizer hX'.1) lam, ZetaTheory.StructuralData.scaledPartition_mean_zero lam X' hX'⟩
  have hCMem3 : C ∈ stabilizerSlice w.A X' := ⟨modelGPrime.fix X' hX', modelGPrime.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ stabilizerSlice w.A X' := K.box _ modelInst _ hCMem3
  have hAFix : Invariant2 Z A := modelP.fix Z hDataZ
  have weightedDirectionalDerivative : Invariant2 Z D := modelG.fix Z hDataZ
  have hADFix : Invariant2 Z (A ⊞₂ D) := EquivariantPartitions.fixed_box hAFix weightedDirectionalDerivative
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := box_sum_rearrange hX' hI modelInst hCMem3 hAFix weightedDirectionalDerivative
  have hBoxEvalEq : pairing2 (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = pairing2 (A ⊞₂ D) v := by
    rw [hT]
    have h := gram_box_sum_split_of_indep hX' hI cN K.zero hADFix hV
    have h0 : pairing2 (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [MetricCone.pairing2, MetricCone.norm2]
    rw [box_comm (0 : w.A.M.F) v, box_zero, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ PrimePowerApproximation.lowDigitSum sc 2 := dist_sum_approx_le H hPAdm hGAdm hζ hDataZ
  have hlip := MetricCone.inner_sub_le_norm_mul_dist v (A ⊞₂ D) (ζ.Y Z)
  have hn := MetricCone.normOf_nonneg v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [hBoxEvalEq, MetricCone.inner_comm (A ⊞₂ D) v, MetricCone.inner_comm (ζ.Y Z) v]
  linarith [mul_comm (norm2 v) (PrimePowerApproximation.lowDigitSum sc 2)]

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
