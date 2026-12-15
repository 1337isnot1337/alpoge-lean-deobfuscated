/- Reading edition
Elementary logarithm and power inequalities that bound log(2N/min(δ,e)) and height
budgets, combined to find a rational point with small projection norm near a scaled
partition element.
-/

module
public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.R.RationalApproxOfPolarSum
public import P.ZeroEstimates.U.UniformRationalPartitionApproximation
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

namespace HeightBounds20

theorem log_one_add_exp_le_add_one {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem log_le_mul_of_le_pow {y Z : ℝ} {k : ℕ} (hy : 0 < y) (hDataZ : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem div_inv_scale_le_pow {Z ρ supportedSet : ℝ} {k : ℕ} (hDataZ : 100 ≤ Z) (hRhoLe12 : ρ ≤ Z) (hParamNonneg7 : 0 ≤ supportedSet) (hParamLeZ : supportedSet ≤ Z) :
    Z / ((24 * (supportedSet + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have hZNonneg8 : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left hRhoLe12 hZNonneg8
  have a2 : Z * ρ * (24 * (supportedSet + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hZNonneg8 hZNonneg8) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (supportedSet + 1) * Z ^ k) = Z * ρ * (24 * (supportedSet + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem scaled_linear_term_le_fourth_pow {Z ρ L₁ : ℝ} {k : ℕ} (hDataZ : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (hRhoNonneg6 : 0 ≤ ρ)
    (hRhoLe12 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (hLOnePos : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have hZNonneg8 : 0 ≤ Z := by linarith
  have hKNonneg17 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul hRhoLe12 a2 (by positivity) hZNonneg8
  have hOneLeZCube : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have hProductEq : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have hScaledLe : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hTwoLe : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have hZFourEq : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem log_ratio_min_le_linear_bound {N Z x supportedSet δ e : ℝ} {k j : ℕ} (hNPos7 : 0 < N) (hN : N ≤ Z ^ 4) (hDataZ : 100 ≤ Z)
    (hx1 : 1 ≤ x) (hXLeZ3 : x ≤ Z) (hParamNonneg7 : 0 ≤ supportedSet) (hParamLeZ : supportedSet ≤ Z) (he : e = (24 * (supportedSet + 1) * Z ^ k)⁻¹)
    (hDeltaBound12 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have hZNonneg8 : 0 ≤ Z := by linarith
  have hOneLeZ : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (supportedSet + 1) * Z ^ k := by positivity
  have hePos : 0 < e := by rw [he]; positivity
  have heLeOne : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ hOneLeZ
    nlinarith
  have hDeltaPos2 : 0 < δ := lt_of_lt_of_le (by positivity) hDeltaBound12
  have hProdLeMin : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right hDeltaPos2.le heLeOne) (mul_le_of_le_one_left hePos.le hδ1)
  have hDeltaInvLe : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) hDeltaBound12
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos hDeltaPos2 hePos) hProdLeMin
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (supportedSet + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have hTwoNBound : 2 * N * (24 * (supportedSet + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have hBoundLePow : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left hXLeZ3 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have hFortyEightLe : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have hPowProdNonneg : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have hMulBound := mul_le_mul_of_nonneg_right hFortyEightLe hPowProdNonneg
    rw [d2] at d1
    rw [d3]
    linarith
  have hRatioBound : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (supportedSet + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (supportedSet + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (supportedSet + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left hDeltaInvLe p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right hTwoNBound (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right hBoundLePow (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min hDeltaPos2 hePos)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos hRatioBound
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := log_le_mul_of_le_pow (k := k + 7) (by positivity) hOneLeZ le_rfl
        have f2 := log_one_add_exp_le_add_one hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem linear_error_le_div {Z x supportedSet ρ N ℓ h : ℝ} {k j : ℕ} (hDataZ : 100 ≤ Z) (hx1 : 1 ≤ x) (hXLeZ3 : x ≤ Z) (hParamNonneg7 : 0 ≤ supportedSet)
    (hParamLeZ : supportedSet ≤ Z) (hRhoNonneg6 : 0 ≤ ρ) (hRhoLe12 : ρ ≤ Z) (hNPos7 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (supportedSet * (Z + 1)) + 0 + 2 * supportedSet * N * ℓ ≤ h / x := by
  have hZNonneg8 : 0 ≤ Z := by linarith
  have hOneLeZ : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ hOneLeZ
  have hKNonneg17 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (supportedSet * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul hRhoLe12 (mul_le_mul hParamLeZ (by linarith) (by linarith) hZNonneg8) (by positivity) hZNonneg8
  have g2 : 2 * supportedSet * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul hParamLeZ hN hNPos7 hZNonneg8
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have hProdBound : 2 * supportedSet * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le hOneLeZ hP1
  have hSumLe : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right hZNonneg8 hP1
    have hZjLe : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) hOneLeZ
    have hLinearLe : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have hCubicLe : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have hExpandLe : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have hTwoZFive : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [hTwoZFive]
    exact mul_le_mul_of_nonneg_left hSumLe (by positivity)
  have hSumLePow : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have hPowSplit : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have hSumEq : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [hPowSplit, hSumEq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hLeH : Z ^ 7 * Z ^ j * x ≤ h := by
    have hMulLeZ : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left hXLeZ3 (by positivity)
    have hPowEq : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have hPowMono : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ hOneLeZ (by omega)
    linarith
  have hsum : ρ * (supportedSet * (Z + 1)) + 0 + 2 * supportedSet * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans hLeH

theorem dist_le2 {supportedSet T e δ' : ℝ} (hParamNonneg7 : 0 ≤ supportedSet) (hT : 0 < T) (he : e = (24 * (supportedSet + 1) * T)⁻¹) (hDeltaPrimeLeE : δ' ≤ e) :
    4 * (supportedSet + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (supportedSet + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (supportedSet + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end HeightBounds20

theorem exists_rational_small_proj_near_partition :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ), Uniform2 V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (Support2.x * (1 + Real.exp (R.Z ^ upperExponent)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : Support2.w.W.M.F, Support2.w.IsRat y (R.Z ^ 20) (Support2.h / Support2.x) ∧ norm2 (fixedProj y) ≤ δ ∧
      dist y (ρ • partitionValue Support2.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨max 1 (21 * ((windowProfileFamily2 : ℝ) + 9)), ?_⟩⟩
  intro Support2 R hx Γ _ V hV hVc ρ hRhoNatGe hRhoLe12 δ hDeltaBound12 hδ1
  have hx1 : 1 ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((windowProfileFamily2 : ℝ) + 9) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hHundredLeZ : 100 ≤ R.Z := R.hundred_le
  have hOneLeZ : 1 ≤ R.Z := by linarith
  have hXLeZ3 : Support2.x ≤ R.Z := by
    have h1 := R.hZLower
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
    have hxa : Support2.x ≤ Support2.x ^ (4 * (a + 30)) := by
      calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
    have hpos : 0 ≤ Support2.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have hScaledLeZ : 21 * ((windowProfileFamily2 : ℝ) + 9) ≤ R.Z := hxc.trans hXLeZ3
  have hHundredLe : 100 ≤ Support2.w.supportedSet := Support2.w.growthBound4.hundred
  have hParamNonneg7 : 0 ≤ Support2.w.supportedSet := by linarith
  have hParamLeZ : Support2.w.supportedSet ≤ R.Z := by
    have : Support2.w.supportedSet ≤ Support2.w.supportedSet ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.scale_le_S
  have hT : R.sc'.T = R.Z ^ windowProfileFamily2 := R.hTPrimeEq
  have hTPos : 0 < R.sc'.T := by rw [hT]; positivity
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hRhoNatGe
  have hRhoPos3 : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (Support2.w.supportedSet + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have hEEq : e = (24 * (Support2.w.supportedSet + 1) * R.Z ^ windowProfileFamily2)⁻¹ := by rw [he, hT]
  have hePos : 0 < e := by rw [he]; positivity
  have heLeOne : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have hOneLeFactor : 1 ≤ 24 * (Support2.w.supportedSet + 1) := by linarith
    have hOneLeT15 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ hOneLeZ
    exact one_le_mul_of_one_le_of_one_le hOneLeFactor hOneLeT15
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have hDeltaOnePos2 : 0 < δ₁ := by rw [hδ₁]; exact div_pos hePos hRhoPos3
  have hDeltaOneLeOne : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self hePos.le hOneLeRho).trans heLeOne
  have hH : AuxiliaryTheory.PrimeCoordinates.H V ≤ R.Z ^ 2 := by
    rw [ZeroEstimates.entropy_eq_log_card_of_uniform hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_near_partition Support2.w hV.1 hOneLeZ hDeltaOnePos2 hDeltaOneLeOne hH
  have hZDivLe : R.Z / δ₁ ≤ R.Z ^ (windowProfileFamily2 + 4) := by
    rw [hδ₁, hEEq]
    exact HeightBounds20.div_inv_scale_le_pow hHundredLeZ hRhoLe12 hParamNonneg7 hParamLeZ
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((windowProfileFamily2 : ℝ) + 4) * R.Z := by
    have := HeightBounds20.log_le_mul_of_le_pow (div_pos (by linarith) hDeltaOnePos2) hOneLeZ hZDivLe
    push_cast at this
    linarith
  have hLOnePos : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hDeltaOnePos2]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ hLOnePos
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • partitionValue Support2.w.W V) ≤ e := by
    rw [MetricCone.dist_smul_smul]
    calc (ρ : ℝ) * dist y₁ (partitionValue Support2.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have hZLeMul : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le hOneLeRho (by linarith)
  have hDeltaPos2 : 0 < δ := lt_of_lt_of_le (by positivity) hDeltaBound12
  have hMinPos : 0 < min δ e := lt_min hDeltaPos2 hePos
  have hMinLeQuarter : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have hOneLeT15 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ hOneLeZ
      have h4 : 4 ≤ 24 * (Support2.w.supportedSet + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (Support2.w.supportedSet + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (Support2.w.supportedSet + 1) := this
          _ ≤ 24 * (Support2.w.supportedSet + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) hOneLeT15
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : InFixedPolar ((ρ • partitionValue Support2.w.W V) ⊞₂ (0 : Support2.w.W.M.F)) := by
    rw [MetricCone.box_zero]
    exact (polar_partitionElement hV.1).smul ρ
  have hz : Support2.w.IsRat (0 : Support2.w.W.M.F) 1 0 := (Ext.IsRat.topPath : Support2.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    exists_rat_approx_of_polar_sum Support2.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le hMinPos hMinLeQuarter
  rw [MetricCone.box_zero] at hud
  have hBound := HeightBounds20.scaled_linear_term_le_fourth_pow hHundredLeZ hScaledLeZ hRhoPos3.le hRhoLe12 hL₁ hLOnePos
  have hNPos7 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := HeightBounds20.log_ratio_min_le_linear_bound hNPos7 hBound hHundredLeZ hx1 hXLeZ3 hParamNonneg7 hParamLeZ hEEq hDeltaBound12 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul hParamLeZ hBound hNPos7.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hOneLeZ (by norm_num)
    linarith
  · exact HeightBounds20.linear_error_le_div hHundredLeZ hx1 hXLeZ3 hParamNonneg7 hParamLeZ hRhoPos3.le hRhoLe12 hNPos7.le hBound hL₂ hScaledLeZ R.hZPowLeH
  · exact HeightBounds20.dist_le2 hParamNonneg7 hTPos he (min_le_right _ _)

end OutputSplit

end ZetaTheory
