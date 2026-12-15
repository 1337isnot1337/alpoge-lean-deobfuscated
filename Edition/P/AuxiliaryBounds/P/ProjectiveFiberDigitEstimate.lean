/- Reading edition
Establishes a generic fiber distance estimate for a finite projective set disjoint from
excluded points under nondegeneracy, profile Gram bounds and error constraints.
-/

module
public import P.AuxiliaryBounds.C.CombinedTestFamilyEstimates
public import P.ZeroEstimates.S.SupportFiberLimitStabilityBound
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

theorem dyadic_scaled_error_le_neg_rpow {t lam e errorParam : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e errorParam k i₀ n om)
    {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg3 : Uniform2 (pair2 firstCoord secondCoord)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n))
    (hF : ∀ v ∈ N, IsAdaptedProjectiveBasis firstCoord secondCoord v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, FixedByFiniteCoordStabilizer (y v))
    (B : OnePoint (ZMod p) → SignedDigitExpansion) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) (L v) ⊞₂ layeredDigitSum system n om (L' v)) ⊞₂ y v) ⊞₂
      (ExceptionRate.exceptionRateNNReal e).toNNReal • (B v).neg2 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((hEval6 N z).eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • pairedCone system n (boundedXProfile t lam e om) (sideLengthProfile e om) firstCoord secondCoord ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (norm2 (hEval6 N z) ^ 2 - lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) +
        blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := embed2 (K := PrimeFieldClosure p) p with hR
  set G := blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om) with hG
  set massSum := mass2 p n (boundedXProfile t lam e om) + mass2 p n (sideLengthProfile e om) with hmb
  set exceptionRateNNReal := ExceptionRate.exceptionRateNNReal e with hExceptionRateDef
  have ht : 0 < t := h.t_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have hLamPos : 0 < lam := by rw [h.hLamEq7]; positivity
  have hExceptionRateNonneg : 0 ≤ exceptionRateNNReal := by rw [hExceptionRateDef, ExceptionRate.exceptionRateNNReal]; linarith [h.tPowInvPos]
  have hExceptionRateLeOne : exceptionRateNNReal ≤ 1 := by rw [hExceptionRateDef, ExceptionRate.exceptionRateNNReal]; linarith [h.power_bound]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hLamPos.le
  have hCoeExceptionRate : ((exceptionRateNNReal.toNNReal : ℝ≥0) : ℝ) = exceptionRateNNReal := Real.coe_toNNReal _ hExceptionRateNonneg
  obtain ⟨sY, hsY⟩ := aux_profiles_decreasing h
  set x0 := pairedCone system n (boundedXProfile t lam e om) (sideLengthProfile e om) firstCoord secondCoord ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : norm2 x0 ^ 2 = G := Cone.SaturatedFiltration.normSq_shiftedStep_eq system sY hsY hCoordPairNondeg3 _
  have hGNonneg : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt hGNonneg
  have hnx : norm2 x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (MetricCone.normOf_nonneg _)]
  have hSLeM : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have hLocalPairingDiff : ∀ u ∈ N, ∀ v : OnePoint (PrimeFieldClosure p),
      ProjectiveFiltration.localPairing v (t.toNNReal • (layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u))) T.b.η -
          t * exceptionRateNNReal * (massSum + δ) ≤
        ProjectiveFiltration.localPairing v (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u)) ⊞₂ y u) ⊞₂
          exceptionRateNNReal.toNNReal • (B u).neg2 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [MetricCone.smul_box t.toNNReal ((layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u)) ⊞₂ y u),
      MetricCone.smul_box t.toNNReal (layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u)) (y u)]
    have e1 := ProjectiveFiltration.local_pairing_add_limit_le T.b.η v
      (t.toNNReal • (layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • exceptionRateNNReal.toNNReal • (B u).neg2 W)
    have e2 := ProjectiveFiltration.local_pairing_add_limit_le T.b.η v
      (t.toNNReal • (layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂ layeredDigitSum system n om (L' u))) (t.toNNReal • y u)
    rw [ProjectiveFiltration.constantLift_smul, MetricCone.inner_smul_left2, hT] at e2
    rw [ProjectiveFiltration.constantLift_smul, ProjectiveFiltration.constantLift_smul, MetricCone.inner_smul_left2, MetricCone.inner_smul_left2, hT, hCoeExceptionRate] at e1
    have h1 : 0 ≤ t * pairing2 (ProjectiveFiltration.constantLift _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * exceptionRateNNReal * (-mass2 p n (boundedXProfile t lam e om) - mass2 p n (sideLengthProfile e om) - δ) ≤
        t * exceptionRateNNReal * pairing2 (ProjectiveFiltration.constantLift _ ((B u).neg2 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le hExceptionRateNonneg)
    rw [hmb]
    linarith
  set scaledBoxStep : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) (L u) ⊞₂
    layeredDigitSum system n om (L' u)) ⊞₂ y u) ⊞₂ exceptionRateNNReal.toNNReal • (B u).neg2 W) with hCover18
  have hPairingAux := T.hDisjointFamily N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, ProjectiveFiltration.localPairing v (t.toNNReal • (layeredDigitSum system n (truncatedProfile om n) (L (Function.invFun R v)) ⊞₂
        layeredDigitSum system n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * exceptionRateNNReal * (massSum + δ) ≤
      ∑ v ∈ N.map R, ProjectiveFiltration.localPairing v (scaledBoxStep (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hWitness => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
    rw [hinv]
    exact hLocalPairingDiff u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hKTToLam : (k : ℝ) * (t * exceptionRateNNReal * (massSum + δ)) = lam * exceptionRateNNReal * (massSum + δ) := by rw [h.hLamEq7]; ring
  have hPairingLower : lam * (G - ε₁ - exceptionRateNNReal * δ) ≤ ProjectiveFiltration.filtrationScore (N.map R) (fun v => scaledBoxStep (Function.invFun R v)) T.b.η := by
    unfold ProjectiveFiltration.filtrationScore at hPairingAux ⊢
    rw [← hExceptionRateDef, ← hmb] at hPairingAux
    linarith
  set ξ := lam.toNNReal • T.b.η with hXiDef
  have hξ : ξ.HasFiniteDegree2 := T.b.hasFiniteDegree.smul _
  have hfb : dist (T.b.η.eval2 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.dist_le4 _
  have hEtaNormBound : norm2 T.b.η ≤ s + ε₁ := by
    rw [← ProjectiveFiltration.normFromZero_genericFiber T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [MetricCone.norm2]
    linarith [dist_triangle (T.b.η.eval2 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have hXiNormBound : norm2 ξ ≤ lam * (s + ε₁) := by
    rw [hXiDef, MetricCone.normOf_smul, hL]
    exact mul_le_mul_of_nonneg_left hEtaNormBound hLamPos.le
  have hx : dist (ξ.eval2 (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [hXiDef, ProjectiveFiltration.eval_smul_of_ne_zero, MetricCone.dist_smul_smul, hL]
    exact mul_le_mul_of_nonneg_left hfb hLamPos.le
  have hD : lam ^ 2 * (G - ε₁ - exceptionRateNNReal * δ) ≤ ProjectiveFiltration.filtrationScore (N.map R) (fun v => scaledBoxStep (Function.invFun R v)) ξ := by
    rw [hXiDef, ProjectiveFiltration.filtrationScore_smul, hL]
    have := mul_le_mul_of_nonneg_left hPairingLower hLamPos.le
    calc lam ^ 2 * (G - ε₁ - exceptionRateNNReal * δ) = lam * (lam * (G - ε₁ - exceptionRateNNReal * δ)) := by ring
      _ ≤ _ := this
  have hn : norm2 ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - exceptionRateNNReal * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + exceptionRateNNReal * δ) := by
    have h1 : norm2 ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (MetricCone.normOf_nonneg _) hXiNormBound 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - exceptionRateNNReal * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + exceptionRateNNReal * δ) := by
      rw [← hsG]; ring
    linarith
  have hStepDistLeTEta : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (scaledBoxStep (Function.invFun R v)) ≤ t * η := by
    intro v hWitness
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
    rw [hinv]
    exact hz u hu
  have key := dist_supportFiberLimit_sq_le p (N.map R) (fun v => z (Function.invFun R v)) (fun v => scaledBoxStep (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn hStepDistLeTEta hx
  rw [Cone.hEval6, ← hR, generic_fiber_projective_limit]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * norm2 ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.hLamEq7]; ring]
    exact mul_le_mul_of_nonneg_left hXiNormBound (mul_nonneg hLamPos.le hη)
  have hb1 : exceptionRateNNReal * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right hExceptionRateLeOne hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left hSLeM hε₀
  have hEpsOneSqLeSelf : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have hEtaSLeEtaM : η * s ≤ η * M := mul_le_mul_of_nonneg_left hSLeM hη
  have hEtaEpsOneLeEta : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have hEpsOneLeMEpsOne : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have hEtaLeMEta : η ≤ M * η := le_mul_of_one_le_left hη hM
  have hErrorSumBound : 4 * ε₁ + 4 * (exceptionRateNNReal * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left hErrorSumBound (sq_nonneg lam)
  linarith

end ZeroEstimates
