/- Reading edition
Bounds the distance between the first combined approximant and the second paired
approximant by the power T^{1/100}, under the mixing step hypotheses and good
approximants.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds
public import P.ZeroEstimates.S.ShiftChainApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_paired_approx_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {firstCell : CellStableFamily w sc q p} {secondCell : CellStableFamily w sc q' ((1 - lam) • g')} {thirdCell : CellStableFamily w sc q ((1 - lam) • g)}
    (hFirstCell : PrimePowerApproximation.CellApproximationBounds firstCell) (hSecondCell : PrimePowerApproximation.CellApproximationBounds secondCell) (hThirdCell : PrimePowerApproximation.CellApproximationBounds thirdCell)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (firstCell.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X') (secondCell.Y X' ⊞₂ thirdCell.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hTPos.le _
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.hundred_le_T]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.width_params_exist]
  set Q : ℕ := ⌈Real.exp x⌉₊ with hQEq5
  have hQPos : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨hQPos.ne'⟩
  have hExpXLeQ : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have hQLtExpXAddOne : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have hXLeLogQ : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) hExpXLeQ
  have hLogQLeS : Real.log Q ≤ s := by
    have hQRealPos : (0 : ℝ) < Q := by exact_mod_cast hQPos
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log hQRealPos h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.exists_good_modulus top H.toBoundedStep.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q hXLeLogQ hLogQLeS
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h] at h1
    simp at h1
  have hw := sc.bounded2 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have hMeasurableBound : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      crossEnergy sc.n b b ≤ s := by
    intro b hBMeasurable hbt
    calc crossEnergy sc.n b b ≤ sc.n * Real.log sc.Y :=
          crossEnergy_le_log_Y hBMeasurable (fun m μ => (hbt m μ).trans (J.le_one m μ)) hOneLeY fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := hMeasurableBound p H.toBoundedStep.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := hMeasurableBound ((1 - lam) • g') (fun m => (H.toBoundedStep.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := hMeasurableBound ((1 - lam) • g) (fun m => (H.toBoundedStep.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.hGLeGPrime m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : CellStableFamily w sc q₀ b), PrimePowerApproximation.CellApproximationBounds ζ →
      crossEnergy sc.n b b ≤ s → ∀ X : SampleDomain → ZMod q₀, Uniform2 X → norm2 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X hX)).2
    have hOneDivTLeOne : 1 / sc.T ≤ 1 := (div_le_one hTPos).2 hOneLeT
    have hs1 : 1 ≤ s := Real.one_le_rpow hOneLeT (by norm_num)
    have hn := normOf_nonneg (ζ.Y X)
    nlinarith
  have hZNondeg : Uniform2 Z := Uniform2.toPaired (E := Z) (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) (E' := X') hIndep
  have hLogQPrimeLeS : Real.log q' ≤ s := by
    have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log hqPrimePos h1).trans (H.log_q_le.trans hxs)
  have hF : norm2 (lam • partitionValue w.A.toEquivariantModel X') ≤ s := by
    rw [normOf_smul]
    have h1 : norm2 (partitionValue w.A.toEquivariantModel X') ≤ √s := ZeroEstimates.normFromZero_partition_le_sqrt w.A.toEquivariantModel hX' id hLogQPrimeLeS
    have hs1 : 1 ≤ s := Real.one_le_rpow hOneLeT (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.lam_le_one
    have h5 := normOf_nonneg (partitionValue w.A.toEquivariantModel X')
    have hLamRight := lam.2
    nlinarith
  have hp := hcell firstCell hFirstCell hgp Z hZNondeg
  have hf := hcell secondCell hSecondCell hgf X' hX'
  have hh := hcell thirdCell hThirdCell hgh Z hZNondeg
  have hA := ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le (firstCell.Y Z) (lam • partitionValue w.A.toEquivariantModel X')
  have hB := ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le (secondCell.Y X') (thirdCell.Y Z)
  have hd := ZeroEstimates.dist_le_normFromZero_add (firstCell.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X') (secondCell.Y X' ⊞₂ thirdCell.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add hTPos]
      norm_num
    have hTPowLower : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have hSevenLeTenPow : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have hTenRpowEqPow : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [hTenRpowEqPow]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg hTPos.le _
    rw [hsplit]
    nlinarith
  linarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
