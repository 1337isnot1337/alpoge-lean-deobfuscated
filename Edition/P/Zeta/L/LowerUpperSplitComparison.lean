/- Reading edition
Proves that the lower family at Z plus the θ-scaled partition term of X′ lies within
T^(1/100) of the upper family at X′, under the standing scale and vanishing-weight
hypotheses.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds
public import P.ZeroEstimates.S.ShiftChainApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem lower_shift_dist_upper_le (hThetaLeOne : θ ≤ 1) (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hMinVanish2 : w.VanishingWeights sc Q (fun m μ => min (a m μ) θ)) (hSubVanish2 : w.VanishingWeights sc Q (fun m μ => a m μ - θ))
    {hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)} {upperFamily : CellStableFamily w sc q' (fun m μ => a m μ - θ)} (hLowerApprox2 : CellApproximationBounds hLower7) (hRangeAux3 : CellApproximationBounds upperFamily)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') (upperFamily.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hOneLeT (by norm_num)
  have hSelfBound : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.VanishingWeights sc Q₀ b → crossEnergy sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.weightSum3
      rw [h] at h1
      simp at h1
    have hw := sc.bounded2 P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc crossEnergy sc.n b b ≤ sc.n * Real.log sc.Y :=
          crossEnergy_le_log_Y J.toBoundedStep.1 J.le_one hOneLeY
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : CellStableFamily w sc q₀ b), CellApproximationBounds ζ →
      crossEnergy sc.n b b ≤ s → ∀ X : SampleDomain → ZMod q₀, Uniform2 X → norm2 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X hX)).2
    have hOneDivTLeOne : 1 / sc.T ≤ 1 := (div_le_one hTPos).2 hOneLeT
    have hn := normOf_nonneg (ζ.Y X)
    nlinarith
  have hZNondeg : Uniform2 Z := Uniform2.toPaired (E := Z) (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) (E' := X') hIndep
  have hLogQPrimeLeS : Real.log q' ≤ s := by
    have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log hqPrimePos h1).trans hLogQBound4
  have hF : norm2 (θ • partitionValue w.A.toEquivariantModel X') ≤ s := by
    rw [normOf_smul]
    have h1 : norm2 (partitionValue w.A.toEquivariantModel X') ≤ √s :=
      ZeroEstimates.normFromZero_partition_le_sqrt w.A.toEquivariantModel hX' id hLogQPrimeLeS
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
    have h5 := normOf_nonneg (partitionValue w.A.toEquivariantModel X')
    have hThetaBound := θ.2
    nlinarith
  have hm := hcell hLower7 hLowerApprox2 (hSelfBound hMinVanish2) Z hZNondeg
  have hr := hcell upperFamily hRangeAux3 (hSelfBound hSubVanish2) X' hX'
  have hScaledPartitionAux := ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le (hLower7.Y Z) (θ • partitionValue w.A.toEquivariantModel X')
  have hd := ZeroEstimates.dist_le_normFromZero_add (hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') (upperFamily.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have hFiveLeTenPow : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have hTenRpowEqPow : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [hTenRpowEqPow]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
