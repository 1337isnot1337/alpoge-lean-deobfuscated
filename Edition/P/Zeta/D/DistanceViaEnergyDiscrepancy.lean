/- Reading edition
Bounds the distance between two lifted families, and between two approximants, by the
square root of the energy discrepancy for weights a and b plus small explicit errors.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.R.RegularGramCrossEnergy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem dist_lifts_le_sqrt_energy (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q b) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (J.Y X) (J'.Y X) ≤ √(energyDistanceSq2 sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.normSq_sub_crossEnergy_le w hX
  have h2 := J'.normSq_sub_crossEnergy_le w hX
  have h3 := J.abs_inner_sub_le_norm_mul_dist w J' hX
  have hd := dist_sq_eq_norm_sq_sub_inner (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.tPowInvPos; have := sc.hundred_le_T; positivity
  unfold energyDistanceSq2
  set D := crossEnergy sc.n a a + crossEnergy sc.n b b - 2 * crossEnergy sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have hSqrtNonneg9 := Real.sqrt_nonneg (sc.e * sc.T)
  have hSqSqrt2 := Real.sq_sqrt he
  have hDLe10 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem dist_approximants_le_sqrt_energy {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc)
    (ballData : w.VanishingWeights sc Q a) (cellFamily : w.VanishingWeights sc Q b)
    (hVanishMid : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + b))) {hLower7 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + b))} (hLowerApprox2 : CellApproximationBounds hLower7)
    {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q b} (hζ : CellApproximationBounds ζ)
    (hζ' : CellApproximationBounds ζ') {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(energyDistanceSq2 sc.n a b) + √(2 / sc.T + lowDigitSum sc 2 ^ 2 / 50) := by
  have h1 := hζ.norm_sq_eq_weighted_step_sum X hX
  have h2 := hζ'.norm_sq_eq_weighted_step_sum X hX
  have h3 := gram_regular_near_crossEnergy hQ hLogQBound4 hT ballData cellFamily hVanishMid hLowerApprox2 hζ hζ' hX
  have hd := dist_sq_eq_norm_sq_sub_inner (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.hundred_le_T; linarith
  have hc : 0 ≤ lowDigitSum sc 1 := by unfold lowDigitSum; positivity
  have he : 0 ≤ 2 / sc.T + lowDigitSum sc 2 ^ 2 / 50 := by positivity
  unfold energyDistanceSq2
  set D := crossEnergy sc.n a a + crossEnergy sc.n b b - 2 * crossEnergy sc.n a b with hD
  set E := 2 / sc.T + lowDigitSum sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have hSqrtNonneg9 := Real.sqrt_nonneg E
  have hSqSqrt2 := Real.sq_sqrt he
  have hDLe10 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end ZetaTheory.PrimePowerApproximation
