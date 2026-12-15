/- Reading edition
Shows that the projected interpolation of two supply families with zero–one nested
profiles lies within the fifth low-digit sum of the target supply family.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.B.BoxCombinationEstimates
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.E.ExistenceOfStepApproximants
public import P.Zeta.M.MixedApproximantDistance
public import P.Zeta.T.TwoScaleWindowAndCutOut
public import P.Zeta.D.DoubledCutOutDistance
public import P.Zeta.S.SquaredDistanceComparison
public import P.Zeta.P.PairedApproximantDistance
public import P.Zeta.C.CombinedGramUpperBound
public import P.Zeta.M.MixedGramLowerBound
public import P.Zeta.A.ApproximantNormBounds
public import P.Zeta.O.OrbitFamilyAndProjectionBound
public import P.Zeta.I.InterpolationEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ZetaTheory.BlockIndex3.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open ZetaTheory.BlockIndex3.ModulusChangeEstimates

theorem interpolation_dist_le (hLamLowerBound : lam ≤ 1) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hBalance6 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : ZeroEstimates.IsDecreasingProfile sc.n p ∧ ZeroEstimates.IsDecreasingProfile sc.n g ∧ ZeroEstimates.IsDecreasingProfile sc.n g' ∧ ZeroEstimates.IsDecreasingProfile sc.n top)
    (hProfileConditions : inducedMap.IsBandConstant p ∧ inducedMap.IsBandConstant g ∧ inducedMap.IsBandConstant g' ∧ inducedMap.IsBandConstant top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (hAdjoinPair : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (hNotDvdDeriv : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile sc.n a → inducedMap.IsBandConstant a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q a)) ∧
      (∃ ζ : CellStableFamily w sc q a, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q' a, PrimePowerApproximation.CellApproximationBounds ζ))
    (hqScaledLe : (q' : ℝ) * sc.T ^ 10 ≤ q) (hqLeExp : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : CellStableFamily w sc q (p + (1 - lam) • g')} {ζ₂ : CellStableFamily w sc q' g} {ζ : CellStableFamily w sc q (p + (1 - lam) • g)}
    (hζ₁ : PrimePowerApproximation.CellApproximationBounds ζ₁) (hζ₂ : PrimePowerApproximation.CellApproximationBounds ζ₂) (hζ : PrimePowerApproximation.CellApproximationBounds ζ)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (stabilizerProj Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • partitionValue w.A.toEquivariantModel X')) (ζ.Y Z) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have H : MixingStep.ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam :=
    ⟨hLamLowerBound, hT, hBalance6, hst, hProfileConditions, hg, hg', hAdjoinPair, hgg', hp, hNotDvdDeriv, htop, hsup, hqScaledLe, hqLeExp⟩
  obtain ⟨⟨chi, hChiSpec⟩, ⟨approxA, hApproxASpec⟩, ⟨tile, hTileSpec⟩, ⟨approxX, hApproxSpec⟩, ⟨normApprox, hNormSpec⟩⟩ := MixingStep.exists_step_approximants H
  have hU : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V →
      Uniform2 fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    nondegenerate_comp_balanced (subVal_isBalanced2 q q')
  have hF : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).1 :=
    nondegenerate_comp_balanced fst_isBalanced
  have hS : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).2 :=
    nondegenerate_comp_balanced snd_isBalanced
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : StructuralData w (ZMod q × ZMod q') :=
    reweight lam Prod.snd (add (ζ₁.toStructuralData.comap2 sh hU) ((ζ₂.toStructuralData.comap2 Prod.snd hS).smul (1 - lam)))
  let y₁ : StructuralData w (ZMod q × ZMod q') := reweight lam Prod.snd (chi.toStructuralData.comap2 sh hU)
  let y₂ : StructuralData w (ZMod q × ZMod q') := add (approxA.toStructuralData.comap2 sh hU) (tile.toStructuralData.comap2 Prod.snd hS)
  let liftedFamily : StructuralData w (ZMod q × ZMod q') := reweight lam Prod.snd (chi.toStructuralData.comap2 Prod.fst hF)
  let y₂' : StructuralData w (ZMod q × ZMod q') := add (approxX.toStructuralData.comap2 Prod.snd hS) (normApprox.toStructuralData.comap2 Prod.fst hF)
  have hsum : ControlledApprox y₀ (add y₁ y₂) (3 * PrimePowerApproximation.lowDigitSum sc 2) := fun W hW =>
    MixingStep.mixed_approx_dist_le (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ hChiSpec hApproxASpec hTileSpec hW
  have hg₁ : ControlledApprox (doubleReweightAndCut 2 Prod.fst Prod.snd y₁) liftedFamily (PrimePowerApproximation.lowDigitSum sc 2) := fun W hW =>
    MixingStep.cut_out_two_dist_le (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hChiSpec hW
  have hg₂ : ControlledApprox (doubleReweightAndCut 2 Prod.fst Prod.snd y₂) y₂' (PrimePowerApproximation.lowDigitSum sc 3) := fun W hW =>
    MixingStep.cut_out_double_dist_le (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hApproxASpec hTileSpec hApproxSpec hNormSpec hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (liftedFamily.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 :=
    MixingStep.dist_sq_compare_le H hChiSpec hApproxASpec hTileSpec hApproxSpec hNormSpec hIndep
  have hLiftedDistLe : dist (liftedFamily.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    MixingStep.dist_paired_approx_le H hChiSpec hApproxSpec hNormSpec hIndep
  have hTNonneg : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLowDigitSumNonneg : ∀ k : ℕ, 0 ≤ PrimePowerApproximation.lowDigitSum sc k := fun k => Real.rpow_nonneg hTNonneg _
  have h23 : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have hHalfPos : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have hFamilyTransfer : ∀ {y y' : StructuralData w (ZMod q × ZMod q')} {e : ℝ}, ControlledApprox (doubleReweightAndCut 2 Prod.fst Prod.snd y) y' e →
      ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := regularize_smul 2 hf hHalfPos Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd (y₁.smul hf)) (liftedFamily.smul hf) (PrimePowerApproximation.lowDigitSum sc 3) := fun W hW =>
    (hFamilyTransfer hg₁ W hW).trans (by rw [hfr]; linarith [hLowDigitSumNonneg 2])
  have hz₂ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (PrimePowerApproximation.lowDigitSum sc 3) := fun W hW =>
    (hFamilyTransfer hg₂ W hW).trans (by rw [hfr]; linarith [hLowDigitSumNonneg 3])
  set D' := dist (liftedFamily.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg hTNonneg _) (hLowDigitSumNonneg 2)
  have hScaledDistEqHalf : dist ((liftedFamily.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [MetricCone.dist_smul_smul, hfr]
  have hScaledDistSqLe : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((liftedFamily.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [hScaledDistEqHalf]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [MetricCone.dist_smul_smul, hfr]
    nlinarith [hd]
  have hmid := ZetaTheory.PrimePowerApproximation.DigitLift.dist_sq_add_cut_le (hLowDigitSumNonneg 3) (by positivity) hz₁ hz₂ hIndep hScaledDistSqLe
  rw [hScaledDistEqHalf] at hmid
  have hsum' : ControlledApprox (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * PrimePowerApproximation.lowDigitSum sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← MetricCone.smul_box, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hsum' _ hIndep
  have hDPrimeNonneg : 0 ≤ D' := dist_nonneg
  have hAddDist : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (liftedFamily.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * PrimePowerApproximation.lowDigitSum sc 3 * √(D' ^ 2 + s) + 4 * PrimePowerApproximation.lowDigitSum sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [hLowDigitSumNonneg 3] : (0 : ℝ) ≤ 4 * PrimePowerApproximation.lowDigitSum sc 3)
    linarith
  have hnum := dist_sum_le_lowDigitSum_four hT (dA := (hf : ℝ) * (3 * PrimePowerApproximation.lowDigitSum sc 2)) (by rw [hfr]; linarith [hLowDigitSumNonneg 2])
    dist_nonneg hDPrimeNonneg hLiftedDistLe hAddDist
  have hScaledZeroDist : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (liftedFamily.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ PrimePowerApproximation.lowDigitSum sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := MixingStep.dist_proj_sq_le3 hIndep (y₀ := y₀.smul hf) (y := ζ.toStructuralData.smul hf) (ε' := (hf : ℝ) * PrimePowerApproximation.lowDigitSum sc 2)
    (δ := (hf : ℝ) ^ 2 * PrimePowerApproximation.lowDigitSum sc 3) hScaledZeroDist
    (fun v hv hVAux => by
      show pairing2 (hf • (liftedFamily.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        pairing2 (hf • ζ.Y Z) v + (hf : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 * norm2 v
      have hSumGramLe : pairing2 ((liftedFamily.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          pairing2 (ζ.Y Z) v + PrimePowerApproximation.lowDigitSum sc 2 * norm2 v := MixingStep.gram_combined_le H hChiSpec hApproxSpec hNormSpec hζ hIndep v hv hVAux
      exact gram_smul_le hf _ _ _ v _ hSumGramLe)
    (by
      show norm2 (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * PrimePowerApproximation.lowDigitSum sc 3 ≤
        pairing2 (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have hGramLower : norm2 (ζ.Y Z) ^ 2 - PrimePowerApproximation.lowDigitSum sc 3 ≤ pairing2 (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        MixingStep.norm_sq_sub_le_gram_mixed H hζ₁ hζ₂ hζ hIndep
      exact sq_norm_smul_sub_le_gram hf _ _ _ hGramLower)
  change dist (stabilizerProj Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (PrimePowerApproximation.lowDigitSum sc 4 + (hf : ℝ) * PrimePowerApproximation.lowDigitSum sc 2) * norm2 (stabilizerProj Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * PrimePowerApproximation.lowDigitSum sc 3 at hpr
  rw [stabilizerProj_smul3, MetricCone.dist_smul_smul, MetricCone.normOf_smul, hfr] at hpr
  set m := stabilizerProj Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := MixingStep.normFromZero_mixed_le H hζ (hF _ hIndep)
  have hN : norm2 m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change norm2 (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * norm2 m + PrimePowerApproximation.lowDigitSum sc 3 := by
    nlinarith [hLowDigitSumNonneg 2, hLowDigitSumNonneg 3, hLowDigitSumNonneg 4]
  exact quadratic_bound_le_lowDigitSum_five hT dist_nonneg hN hD

end ZetaTheory.BlockIndex3.ProductInterpolation
