/- Reading edition
Derives explicit numerical consequences of the regime parameter hypotheses, including a
width lower bound, monotonicity and specialization of admissibility in the exponent, and
several additive error budgets staying below one.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ParameterBounds4

section LevelBounds3
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem pow_ten_le_width (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hThreeLeW : 1 ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) hParams9.hKappaBound10
  have h2 : S ^ κ ≤ (S * g.levelScale2 L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hThreeLeW) κ
  have h3 : g.β ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2
    exact le_mul_of_one_le_right g.beta_pos.le hThreeLeW
  have h4 : g.scaledLevel2 L ≤ g.scaledLevel2 L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.beta_pos.le.trans h3) (one_le_pow₀ hm1)
  linarith [hParams9.hSPowLeBeta2, hParams9.hLowerLe]

theorem size_params_and_prime_power_bound (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : IsAdmissibleModulus κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    SizeParams ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hVarPos := pow_ten_le_width hParams9
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) hVarPos
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hWdPos.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have hEightSPowLeBasePow : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have hBaseTenLeKappa2 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 hParams9.hKappaBound10
    have hSPowTenLeBaseTen : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have hEightLeSPowSeventy : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right hEightLeSPowSeventy (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hParams9.hKappaBound10] : κ ≠ 0)
    linarith [hParams9.hEllSqBound, hParams9.hBaseBound9]
  have hLogQLeS : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hParams9.hBaseBound9]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hParams9.hKappaBound10])
    linarith [hq.2, hParams9.hMPowLe3]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have hPowNonneg13 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨hLogQLeS, fun P hP' => ?_⟩, hP⟩
  have hAtPrime := hP P hP'
  have hPowNonneg13 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have hSTwentyLeForty : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem admissibleModulus_mono (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : IsAdmissibleModulus κ ω m ℓ S wd n q) : IsAdmissibleModulus κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hVarPos := pow_ten_le_width hParams9
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) hVarPos
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem admissibleModulus_one_of_double (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q) : IsAdmissibleModulus κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) (pow_ten_le_width hParams9)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.primeGe P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem error_budget_le_one (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := hParams9.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have hTwoPowNonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := hParams9.hCastBound3
  have hMThirtyLeS : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [hParams9.hKappaBound10])) hParams9.hMPowLe3
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hParams9.hKappaBound10] : κ ≠ 0)
    linarith [hParams9.hEllSqBound, hParams9.hBaseBound9]
  have hEllNonneg : 0 ≤ ℓ := by linarith [hParams9.hBaseBound9]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have hUNonneg : 0 ≤ U := by positivity
  have hTwoPowInvLeTwoU : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ hTwoPowNonneg hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hTwoPowSqInvLeFourU : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have hInvMThirtyLeU : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have hOneDivSLeU : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) hMThirtyLeS) hInvMThirtyLeU
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) hMThirtyLeS
    positivity
  have hULeOneDivHundred : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have hTwoPowSqInvNonneg : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have hThreeDivS : 3 / S = 3 * (1 / S) := by ring
  have hFourDivS : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [hThreeDivS]; linarith, by rw [hFourDivS]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have hELeSixteenU : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have hENonneg : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have hTwoMEllNonneg : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 hELeSixteenU hENonneg (by positivity)
    have h3 := mul_le_mul h2 hz hTwoMEllNonneg (by positivity)
    nlinarith
  have hScaledProductEq : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have hScaledInvTenLeInvFour : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem growth_budget_bounds (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hOneLeScaledL : (1 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
  have hκ := hParams9.hKappaBound10
  have hThreeLeW : 1 ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) hParams9.hSkLe
  have hOneLeK : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have hSElevenLeKS : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have hOneLeKS : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) hSElevenLeKS
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) hSElevenLeKS 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ hOneLeKS hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) hOneLeK
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [hParams9.hKPowLe]
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2
    exact le_mul_of_one_le_right g.beta_pos.le hThreeLeW
  have hj1 : (1 : ℝ) ≤ g.scaledLevel2 L := le_trans hOneLeBeta hj
  have hGAtLLeWidth : g.scaledLevel2 L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) hParams9.hLowerLe
  have hSThirtyOneLeWidth : S ^ 31 ≤ wd := by linarith
  have hOneLeWidth : (1 : ℝ) ≤ wd := by linarith
  have hMTwelveLeWidth : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.scaledLevel2 L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [hParams9.hLowerLe]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) hParams9.hCastBound3 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ hOneLeScaledL
  have hScaledEllPowLeM : (200 * ℓ) ^ κ ≤ (m : ℝ) := hParams9.hEllSqBound
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with hAEq5
  set M : ℝ := (m : ℝ) * wd with hMDef
  set scaledEllPow : ℝ := (200 * ℓ) ^ κ with hLevelDef2
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have hASqProductNonneg : 0 ≤ A ^ 2 * m * M * scaledEllPow := by positivity
  have hX1 : A * (A * m * M * scaledEllPow) = A ^ 2 * m * M * scaledEllPow := by ring
  have hFiveASqProductEq : A * (A * (5 * (m * M) * scaledEllPow)) = 5 * (A ^ 2 * m * M * scaledEllPow) := by ring
  have hOneLeMPoly : (1 : ℝ) ≤ m * scaledEllPow := one_le_mul_of_one_le_of_one_le hm1 hP1
  have hOneLeASq : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have hASqMLeProduct : A ^ 2 * M ≤ A ^ 2 * m * M * scaledEllPow := by
    have : A ^ 2 * m * M * scaledEllPow = A ^ 2 * M * (m * scaledEllPow) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) hOneLeMPoly
  have hMLeProduct : M ≤ A ^ 2 * m * M * scaledEllPow := le_trans (le_mul_of_one_le_left (by positivity) hOneLeASq) hASqMLeProduct
  have hSThirtyOneLeProduct : S ^ 31 ≤ A ^ 2 * m * M * scaledEllPow := by linarith
  have hXm : A ^ 2 * m * M * scaledEllPow ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * scaledEllPow ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * scaledEllPow = A ^ 2 * (m * M) * scaledEllPow := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       hScaledEllPowLeM (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * scaledEllPow ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [hMDef]; ring
  have hKappaAddThreePow : (200 * ℓ) ^ (κ + 3) = scaledEllPow * (200 * ℓ) ^ 3 := by rw [hLevelDef2, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hScaledMFifteenWidthLeG : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have hMSevenLeWidthCube : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ hOneLeWidth (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left hMSevenLeWidthCube (by positivity)
      linarith [hParams9.hPowFourLe]
    have hTwelveSThirtyOneLeG : 12 * S ^ 31 ≤ G := by
      have hTwelveLeSNineteen : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right hTwelveLeSNineteen (by positivity)
          _ = S ^ 50 := by ring
      linarith [hParams9.growth_scale.2.1]
    have hSThirtyLeThirtyOne : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, hFiveASqProductEq]
    nlinarith
  ·
    rw [hX1, hFiveASqProductEq, hKappaAddThreePow]
    have : 11 * (A ^ 2 * m * M * scaledEllPow) ≤ A ^ 2 * m * M * (scaledEllPow * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (scaledEllPow * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * scaledEllPow) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 hASqProductNonneg
    linarith
  ·
    have hKappaAddThreePowLeMSq : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ hOneLeScaledL (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = scaledEllPow * scaledEllPow := by rw [hLevelDef2, pow_add]
      have h3 : scaledEllPow * scaledEllPow ≤ (m : ℝ) * m := mul_le_mul hScaledEllPowLeM hScaledEllPowLeM (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ hKappaAddThreePowLeMSq (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [hMDef]; ring
    have hExtendedProductNonneg : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ hExtendedProductNonneg hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have hOneLeBase : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWidth
      nlinarith
    have hScaledWidthSqLeBaseTen : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have hMTwelveLeWidthEight : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans hMTwelveLeWidth (le_self_pow₀ hOneLeWidth (by norm_num))
      have hOneLeSTen : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ hOneLeSTen (by norm_num) (by positivity)
      apply mul_le_mul _ hMTwelveLeWidthEight (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have hBaseTenLeKappa : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hOneLeBase hκ
    linarith [hParams9.hXLeLambda]

end LevelBounds3

end ParameterBounds4
end ZeroEstimates
