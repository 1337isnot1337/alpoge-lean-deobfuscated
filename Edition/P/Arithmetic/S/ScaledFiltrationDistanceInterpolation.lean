/- Reading edition
Bounds the distance between scaled filtration images using equal centered norms and a
pairing estimate, then combines intermediate results into a window weight estimate.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem interp {L : Type} [CompleteValuedLattice L] (v : FiltrationPlace L) (x0 x1 z : Filtration2 L) (m : ℝ≥0) (X c : ℝ)
    (hNormEq29 : norm2 x0.centerByFirstMoment = X) (hX1 : norm2 x1.centerByFirstMoment = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.centeredLift (m • z))) :
    dist (v.centeredLift (m • x0)) (v.centeredLift (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hXNonneg : 0 ≤ X := hNormEq29 ▸ normOf_nonneg _
  have m0 : (0 : ℝ) ≤ m := m.2
  have hDistLe : dist (v.centeredLift (m • x0)) (v.centeredLift (m • z)) ≤ 2 * m := by
    refine (v.centeredLift_bounds _ _).1.trans ?_
    rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul]
    have h : dist x0.centerByFirstMoment z.centerByFirstMoment ≤ 2 := (Filtration2.dist_centerByFirstMoment_le v.mass_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.centeredLift (m • x0)) IntegrableChain.o = m * X := by
    rw [v.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, hNormEq29]
  have ho : dist (v.centeredLift (m • z)) IntegrableChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.centeredLift (m • z)) (v.centeredLift (m • x0)) IntegrableChain.o,
        dist_comm (v.centeredLift (m • z)) (v.centeredLift (m • x0))]
  have hvol := (v.centeredLift_bounds (m • z) (m • z)).2.1
  have hVolume := (v.inner_le_busemann (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.centeredLift (m • z)) = m * v.b x1 (v.centeredLift (m • z)) := by
    have h := v.busemann_smul_shift m 0 x1 (v.centeredLift (m • z))
    rwa [Filtration2.translate_zero] at h
  rw [bs, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, hX1] at hVolume
  have d0 := dist_nonneg (x := v.centeredLift (m • z)) (y := IntegrableChain.o)
  have sq : dist (v.centeredLift (m • z)) IntegrableChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.centeredLift (m • z)) (v.centeredLift (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.centeredLift (m • x0)) (v.centeredLift (m • z)) (v.centeredLift (m • x1))]

theorem interpolation_of_fiber_estimates (incidentLineFiber : AdaptedOfWithinBounds) (truncatedSupportFiber : LeftEstimate) (fiberBound : CenteredFiberNormInvariant) : FiltrationInterpolation := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hWithinZeroOne : F.withinBounds (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hIncident := incidentLineFiber F (0, 1) hWithinZeroOne
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.valuationPairing F.E (by simpa [intPairToRat] using hIncident)
  have hTotalRadius : F.E.totalRadius = k * ρ := by simp [LocalModels.Data2.totalRadius, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.component2]; exact d.D_actOn _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTotalRadius, F.H_eq_map_weight,
        Datum3.UpperStack]
    push_cast
    ring
  dsimp only
  have hWithinU : F.withinBounds ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hIncidentU := incidentLineFiber F ((u : ℤ), 1) hWithinU
  obtain ⟨hCongruenceReps, hMemSupport, -, -⟩ := truncatedSupportFiber F S (0, 1) hy hWithinZeroOne
  obtain ⟨z, hPartition, -, hDist, hOfIntPair⟩ := FiltrationApproximation.exists_finite_approx_smul d hCongruenceReps ((k : ℝ≥0)⁻¹)
  have hGradedZ : LocalModels.IsIntegerStep z (ρ + 1) := by
    have h := hOfIntPair _ hMemSupport
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [intPairToRat] using hIncidentU) hPartition hGradedZ
  have hTruncatedPairing := LocalModels.truncatedLocalPairing_lower_bound A.mass F.E.toData2 hk 1 (by simp) (by simpa [intPairToRat] using hIncident) k (by simp)
      (by positivity) z (ρ + 1) hGradedZ
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at hTruncatedPairing
  have short := Filtration2.dist_centerByFirstMoment_le (A.pl ℓ).mass_eq_one z ((k : ℝ≥0)⁻¹ • F.E.eval2 (0, 1))
  rw [Filtration2.centerByFirstMoment_smul] at short
  have e0 : F.eval2 (0, 1) = F.E.eval2 (0, 1) := by
    simp only [Datum3.eval2, intPairToRat, Int.cast_zero, Int.cast_one]
  have e1 : F.eval2 ((u : ℤ), 1) = F.E.eval2 (((u : ℤ) : ℚ), 1) := by
    simp only [Datum3.eval2, intPairToRat, Int.cast_one]
  have hDistScaled : dist z ((k : ℝ≥0)⁻¹ • F.E.eval2 (0, 1)) ≤ 2 := by rw [← e0]; exact hDist
  have hNormFiberNonneg : 0 ≤ norm2 (F.E.eval2 (0, 1)).centerByFirstMoment := normOf_nonneg _
  have hQ : norm2 (F.E.eval2 (0, 1)).centerByFirstMoment ^ 2 / k - 2 * norm2 (F.E.eval2 (0, 1)).centerByFirstMoment ≤
      (F.E.h A.mass).truncatedLocalPairing 1 z (ρ + 1) - z.firstMoment * ∑ v, (F.E.z v).firstMoment := by
    nlinarith [hTruncatedPairing, mul_le_mul_of_nonneg_right (short.trans hDistScaled) hNormFiberNonneg]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((norm2 (F.eval2 (0, 1)).centerByFirstMoment / k) ^ 2 - 2 * (norm2 (F.eval2 (0, 1)).centerByFirstMoment / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.eval2 ((u : ℤ), 1))
          ((A.pl ℓ).centeredLift (m • z)) := by
    have h := (A.pl ℓ).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (F.eval2 ((u : ℤ), 1)) ((A.pl ℓ).centeredLift (m • z))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (norm2 (F.E.eval2 (0, 1)).centerByFirstMoment ^ 2 / k - 2 * norm2 (F.E.eval2 (0, 1)).centerByFirstMoment) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.eval2 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).centeredLift (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hNormEq29 : norm2 ((k : ℝ≥0)⁻¹ • F.eval2 (0, 1)).centerByFirstMoment = norm2 (F.eval2 (0, 1)).centerByFirstMoment / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm2 ((k : ℝ≥0)⁻¹ • F.eval2 ((u : ℤ), 1)).centerByFirstMoment = norm2 (F.eval2 (0, 1)).centerByFirstMoment / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, fiberBound F _ _ hWithinU hWithinZeroOne, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (interp (A.pl ℓ) _ _ z m _ _ hNormEq29 hX1 hDist hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem interpolation_of_laws_and_estimates : LocalDistanceOfFiberBoundsAndNorm := fun _ _ _ incidentLineFiber truncatedSupportFiber fiberBound => interpolation_of_fiber_estimates incidentLineFiber truncatedSupportFiber fiberBound

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation
