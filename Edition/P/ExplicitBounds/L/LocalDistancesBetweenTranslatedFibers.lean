/- Reading edition
For isFiniteBasic y, 2 ≤ k and N < 0, uses Busemann bounds to build τ₀ ≥ 0 with log-sum
≤ F.degreeBudget3 S bounding v_ℓ(u) • k⁻¹-scaled fiber distances at 0 and u > 0.
-/

import P.ExplicitBounds.F.FiberInvariantsAndInterlacingMass
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithBounds.TowerApproximation2

def localFiberDistanceBounds : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n),
    A.isFiniteBasic y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.degreeBudget3 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).centeredLift (m • (k : ℝ≥0)⁻¹ • F.fiber2 (0, 1)))
            ((A.pl ℓ).centeredLift (m • (k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm2 (F.fiber2 (0, 1)).centerByFirstMoment / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem place_dist_le_of_pairing_bound {L : Type} [CompleteValuedLattice L] (v : FiltrationPlace L) (x₀ x₁ z : Filtration2 L)
    (m : ℝ≥0) (X c : ℝ) (hX0 : norm2 x₀.centerByFirstMoment = X) (hX₁ : norm2 x₁.centerByFirstMoment = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.centeredLift (m • z))) :
    dist (v.centeredLift (m • x₀)) (v.centeredLift (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := hX0 ▸ normOf_nonneg _
  have hm : (0 : ℝ) ≤ m := m.2
  have hDistLeTwoM : dist (v.centeredLift (m • x₀)) (v.centeredLift (m • z)) ≤ 2 * m := by
    refine (v.centeredLift_bounds _ _).1.trans ?_
    rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul]
    have h : dist x₀.centerByFirstMoment z.centerByFirstMoment ≤ 2 :=
      (Filtration2.dist_centerByFirstMoment_le v.mass_eq_one x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.centeredLift (m • x₀)) IntegrableChain.o = m * X := by
    rw [v.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, hX0]
  have ho : dist (v.centeredLift (m • z)) IntegrableChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.centeredLift (m • z)) (v.centeredLift (m • x₀)) IntegrableChain.o,
      dist_comm (v.centeredLift (m • z)) (v.centeredLift (m • x₀))]
  have hPairProp := (v.inner_le_busemann (m • x₁) (m • z)).2 _ (v.centeredLift_bounds (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.centeredLift (m • z)) = m * v.b x₁ (v.centeredLift (m • z)) := by
    simpa [Filtration2.translate_zero] using v.busemann_smul_shift m 0 x₁ (v.centeredLift (m • z))
  rw [bs, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, hX₁] at hPairProp
  have sq : dist (v.centeredLift (m • z)) IntegrableChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.centeredLift (m • z)) (v.centeredLift (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.centeredLift (m • x₀)) (v.centeredLift (m • z)) (v.centeredLift (m • x₁))]

theorem local_fiber_distance_bounds : localFiberDistanceBounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.IsAdmissiblePair (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have hAdapted0 := adapted_of_admissiblePair F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.degreeEstimates.valuationPairing F.nodeIntegralSupportData (by simpa [intPairToRat] using hAdapted0)
  have hEqMulRho : F.nodeIntegralSupportData.totalRadius = k * ρ := by simp [LocalModels.Data2.totalRadius, F.radius_eq]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.nodeIntegralSupportData.z v) = d.D y := fun v => by
      rw [F.zEq]; exact d.D_actOn _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEqMulRho,
      F.H_eq, TranslationFamily.degreeBudget3]
    push_cast
    ring
  dsimp only
  obtain ⟨hApprox, hBound, -, -⟩ := fiber_arithmetic_bounds F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, hzFin, -, hzBound, hzApprox⟩ := FiltrationApproximation.exists_finite_approx_smul d hApprox ((k : ℝ≥0)⁻¹)
  have hzRhoBound : LocalModels.IsIntegerStep z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := hzApprox _ hBound
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [intPairToRat] using adapted_of_admissiblePair F _ (adm u u.cast_nonneg)) hzFin hzRhoBound
  have hTruncatedPairing := LocalModels.truncatedLocalPairing_lower_bound A.mass F.nodeIntegralSupportData.toData2 hk 1
      (by simp) (by simpa [intPairToRat] using hAdapted0) k (by simp)
    (by positivity) z (ρ + 1) hzRhoBound
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at hTruncatedPairing
  have short := Filtration2.dist_centerByFirstMoment_le (A.pl ℓ).mass_eq_one z ((k : ℝ≥0)⁻¹ • F.fiber2 (0, 1))
  rw [Filtration2.centerByFirstMoment_smul] at short
  have e₀ : F.fiber2 (0, 1) = F.nodeIntegralSupportData.eval2 (0, 1) := by
    simp only [TranslationFamily.fiber2, intPairToRat, Int.cast_zero, Int.cast_one]
  have e₁ : F.fiber2 ((u : ℤ), 1) = F.nodeIntegralSupportData.eval2 (((u : ℤ) : ℚ), 1) := by
    simp only [TranslationFamily.fiber2, intPairToRat, Int.cast_one]
  rw [← e₀] at hTruncatedPairing
  set X := norm2 (F.fiber2 (0, 1)).centerByFirstMoment with hX
  have hXNonneg : 0 ≤ X := normOf_nonneg _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.nodeIntegralSupportData.h A.mass).truncatedLocalPairing 1 z (ρ + 1) - z.firstMoment * ∑ v, (F.nodeIntegralSupportData.z v).firstMoment := by
    nlinarith [hTruncatedPairing, mul_le_mul_of_nonneg_right (short.trans hzBound) hXNonneg]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1)) ((A.pl ℓ).centeredLift (m • z)) := by
    have h := (A.pl ℓ).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (F.fiber2 ((u : ℤ), 1)) ((A.pl ℓ).centeredLift (m • z))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have hNormDivK : norm2 ((k : ℝ≥0)⁻¹ • F.fiber2 (0, 1)).centerByFirstMoment = X / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : norm2 ((k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1)).centerByFirstMoment = X / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul,
      centered_fiber_norm_invariant F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (place_dist_le_of_pairing_bound (A.pl ℓ) _ _ z m _ _ hNormDivK hX₁ hzBound hb).trans (le_of_eq ?_)
  congr 2
  ring

end ArithBounds.CoordinateTranslation
