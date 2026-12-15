/- Reading edition
States that for large enough bound parameter and large x, the chosen setup and refinement
satisfy ordering, admissibility and smallness inequalities among the radii, the bound
quantity and the scaled sector count.
-/

module

public import P.Zeta.N.NormalizedModelIdentities
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.Zeta.E.EventualLogarithmicDomination

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ParameterRegimeBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_rank_and_error_bounds : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      Support2.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (Support2.sc.n : ℝ) ≤ R.Z ∧ IsAdmissibleExtension Support2.w R.sc' Support2.sc.n Support2.q ∧
      0 ≤ Support2.twiceSquareScale ∧ Support2.twiceSquareScale ≤ R.β * R.Z ∧ (R.r' : ℝ) * Support2.a₀ ≤ Support2.twiceSquareScale ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ComponentIndex2 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 scale windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨witness, hF⟩ := hF bound5 scale windowProfileFamily2 upperExponent c B
  obtain ⟨xThreshold, hThreeLe3, hB⟩ := EventualLogInequality.hundred_le_lam ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max witness xThreshold, fun Support2 R hx => ?_⟩
  have hxF : witness ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxB : xThreshold ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, hFifthProp, -, -, -, -, -, hP, -⟩ := hF Support2 R hxF
  obtain ⟨hxRange, hBound⟩ := hB Support2.x hxB
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans hThreeLe3 hxB
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hS := Support2.hSieve2
  have hOneLeT : (1 : ℝ) ≤ Support2.sc.T := by linarith [Support2.sc.hundred_le_T]
  have hOneLeH : (1 : ℝ) ≤ Support2.h := le_trans (one_le_pow₀ hOneLeT) hS.hPowLeH
  have hLoGeOne : (1 : ℝ) ≤ Support2.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT)) hS.lamLower
  have hLoLeY : Support2.sc.lo ≤ Support2.sc.Y := Support2.sc.lo_le_Y
  have hLogYLe : Real.log Support2.sc.Y ≤ B * Real.log Support2.x := hS.hLogBound18
  have hn : Support2.sc.n = ⌈Support2.x⌉₊ := hS.n_eq
  have hnx : (Support2.sc.n : ℝ) ≤ Support2.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hQGeFive : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
  have hQLeK0 : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.hQK0
  have hOneLeLogQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLogQLe3 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) hQLeK0
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have hLogQZeroUpper4 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log Support2.x := by
    have h1 := Real.log_le_log (by linarith) R.hLogQBound5
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have hLogQZeroNonneg2 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have hxSqLog := Support2.xsq_le_log
  have hSField := Support2.log_two_mul_cube_le
  have hQPos3 : (0 : ℝ) < Support2.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Support2.qNeZero.out)
  have hLogqLt : Real.log Support2.q < (R.r' + 1) * Real.log Q + Support2.sc.n * Real.log R.q₀ + 3 * Real.log Support2.sc.lo := by
    have h := Real.log_lt_log hQPos3 R.hqUpper
    have hQPowNe2 : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have hQ0PowNe : ((R.q₀ : ℝ) ^ Support2.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have hLoPowNe : (Support2.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero hQPowNe2 hQ0PowNe) hLoPowNe, Real.log_mul hQPowNe2 hQ0PowNe, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have hLogLoLe : Real.log Support2.sc.lo ≤ B * Real.log Support2.x :=
    le_trans (Real.log_le_log (by linarith) hLoLeY) hLogYLe
  have e1 : (Support2.sc.n : ℝ) * Real.log Q ≤ (Support2.x + 1) * Real.log K₀ :=
    mul_le_mul hnx hLogQLe3 (by linarith) (by linarith)
  have e2 : (Support2.sc.n : ℝ) * Real.log R.q₀ ≤ (Support2.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log Support2.x) :=
    mul_le_mul hnx hLogQZeroUpper4 hLogQZeroNonneg2 (by linarith)
  have hLogK0Le : Real.log K₀ ≤ (Support2.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have hNLogLe2 : (Support2.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, hLogK0Le, hLogLoLe, hxRange, hxSqLog, hLogqLt, hLogQLe3]
  have hnr : Support2.sc.n ≤ R.r' := by
    have : (Support2.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right hNLogLe2 (by linarith)
    exact_mod_cast this
  have hQPosReal : (0 : ℝ) < Q := by linarith
  have hOneLeProd3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hLoGeOne)
  have hQPowLeQ : (Q : ℝ) ^ R.r' ≤ Support2.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left hOneLeProd3 (pow_pos hQPosReal _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := by ring
      _ ≤ Support2.q := R.hqLower2
  have hRLogLe : (R.r' : ℝ) * Real.log Q ≤ Real.log Support2.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hQPosReal _) hQPowLeQ
  have hRLe : (R.r' : ℝ) ≤ 2 * Support2.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeLogQ
    linarith
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.ha0_2
  have hX120Le : Support2.x ^ (120 : ℕ) ≤ Support2.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hQ0PowLe : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hProdLeZ : (R.q₀ : ℝ) ^ 3 * Support2.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul hQ0PowLe hX120Le (by positivity) (by positivity)) R.hZLower
  have hOneLeQZeroCube : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hX120LeZ : Support2.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) hOneLeQZeroCube) hProdLeZ
  have hEightLe : (8 : ℝ) ≤ Support2.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ Support2.x) 112)
  have hEightX8Le : 8 * Support2.x ^ 8 ≤ Support2.x ^ 120 := by
    have h1 : Support2.x ^ 120 = Support2.x ^ 8 * Support2.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hEightLe (by positivity)
  have hxPowLe2 : Support2.x ^ 2 ≤ Support2.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have hTwoX2Le : 2 * Support2.x ^ 2 ≤ Support2.x ^ 120 := by linarith [hEightX8Le, hxPowLe2, sq_nonneg Support2.x]
  have hThreeXLe : 3 * Support2.x ≤ Support2.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have hXSuccLe : Support2.x + 1 ≤ 2 * Support2.x ^ 2 := by linarith
  have ha₀ : Support2.a₀ = Support2.h * Support2.x := rfl
  have hDefEq : Support2.twiceSquareScale = 2 * Support2.x ^ 2 * Support2.a₀ := rfl
  have hA0Nonneg : 0 ≤ Support2.a₀ := by rw [ha₀]; positivity
  have hQ0CubePos : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have hNLe : Support2.sc.n ≤ Support2.exponentBound := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have hYGeOne : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, Support2.sc.seven_le_Y]
  obtain ⟨hA1, hA2⟩ := hFifthProp
  have hLoNonneg : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.hLoPrimeEq]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * Support2.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left hTwoX2Le hQ0CubePos.le) hProdLeZ
  have hP1 : (1 : ℝ) ≤ Fintype.card R.ComponentIndex2 := by
    have : 0 < Fintype.card R.ComponentIndex2 := by
      have : 0 < R.componentInterval := by unfold RefinedSetup.componentInterval blockCount2; omega
      have : 0 < Support2.I := R.I_pos
      simp only [RefinedSetup.ComponentIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans hRLe (le_trans hTwoX2Le hX120LeZ), le_trans hnx (le_trans hXSuccLe (le_trans hTwoX2Le hX120LeZ)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hYGeOne hNLe) hLoNonneg) hA1) hA2,
    by rw [hDefEq]; positivity, ?_, ?_, ?_⟩
  · rw [hDefEq, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ hQ0CubePos]
    have := mul_le_mul_of_nonneg_left hZ2 hA0Nonneg
    linarith
  · rw [hDefEq]
    exact mul_le_mul_of_nonneg_right hRLe hA0Nonneg
  · have hXNegEightEqInv : Support2.x ^ (-8 : ℝ) = (Support2.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hZPos : (0 : ℝ) < R.Z := by linarith [R.hundred_le]
    have key : 8 * (Fintype.card R.ComponentIndex2 : ℝ) * Support2.x ^ 8 ≤ Support2.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.ComponentIndex2 : ℝ) * (8 * Support2.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans hEightX8Le hX120LeZ) (by positivity) hZPos.le
      have h2 : (1 : ℝ) ≤ Support2.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 hOneLeQZeroCube
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [hXNegEightEqInv, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have hxPowPos2 : (0 : ℝ) < Support2.x ^ 8 := by positivity
    have lhs : 2 * (Support2.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.ComponentIndex2 : ℝ)) =
        Support2.a₀ * (8 * Fintype.card R.ComponentIndex2) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : Support2.I * Support2.a₀ * (Support2.x ^ 8)⁻¹ = Support2.a₀ * Support2.I / Support2.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) hxPowPos2]
    have := mul_le_mul_of_nonneg_left key hA0Nonneg
    linarith

end ZetaTheory.ParameterRegimeBounds
