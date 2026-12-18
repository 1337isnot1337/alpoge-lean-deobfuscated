/- Reading edition
Proves bounded_tower_approximation via exists_weighted_tower_approx. Under
PrimeFrameScaleBounds, LargeScaleConditions, ApproxUniform for π ≤ J^(-1/2), |σ|n ≤ t^7,
and ∑ a ≤ t^3, yields finite integer-step y with d.D y and towerApproximation bounds.
-/

import P.ExplicitBounds.I.IntegerStepTowerConstruction
import P.ExplicitBounds.T.TowerApproximationTransformations
import P.ExplicitBounds.T.TowerApproximationMetricBounds
import P.ExplicitBounds.M.ModularApproximationExistence

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

def boundedTowerApproximation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PrimeFrameScaleBounds S b J t → LargeScaleConditions n b C S.degreeEstimateConstant J t → (∀ α, z α ∈ S.sizes ∧ ApproxUniform (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊t ^ (b + 16)⌋₊ ∧ S.IsBoundedFiniteIntegerStep y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          weightedLevelMass n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      towerApproximation S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma probability_power_bounds {J : ℝ} (hSixtyFourLeJ : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJPos : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hJPos.le _
  have hPowScale (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJPos.le]
  have hSixthPowEqInv : s ^ 6 = J⁻¹ := by rw [hPowScale]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [hPowScale]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [hPowScale]; norm_num
  have hsLeHalf : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [hSixthPowEqInv]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) hSixtyFourLeJ
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← hSixthPowEqInv]
  have hsPowLeHalf : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hsLeHalf
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hsPowLeHalf (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left hsLeHalf (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left hsLeHalf hs0]

private lemma weighted_mass_eq_sum {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, weightedLevelMass n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [GrowthScaleModels.weightedLevelMass, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma degree_bound_eq_weighted_mass {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    weightedErrorBound S z a =
      (1 + S.relativeLiftDegreeError) * ∑ α, weightedLevelMass n S.κ
          (fun j => a (α, j)) * z α + S.degreeBudget * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) := by
  simp only [weightedErrorBound, GrowthScaleModels.weightedLevelMass, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma total_step_count_bound {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have htNonneg2 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg htNonneg2 (b + 15)]

private lemma step_power_le_quarter_power {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (hPowBLeJ : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans hPowBLeJ
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma sq_le_of_le_quarter_power {R : ℕ} {J : ℝ} (hZeroLeJ : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul hZeroLeJ]; norm_num

private lemma degree_remainder_bound {t L J errorRate s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (hZeroLeJ : 0 ≤ J)
    (hCoeffBound17 : errorRate ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    errorRate * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have htPos : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have htPowLeX : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : errorRate * s ≤ X * J :=
    calc errorRate * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul hCoeffBound17 hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have hTwicePowLeProduct : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg htPos.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hTwicePowLeProduct hZeroLeJ]

private lemma total_degree_le_half_cube {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (hhNonneg2 : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (hLNonneg8 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (hScaledPowLeJ : (t ^ b) ^ 2 * t ^ 7 ≤ J) (hJLarge2 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have hOneLeT : 1 ≤ t := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ hOneLeT)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have hCubeLower : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have hOneLeFourthPow : 1 ≤ t ^ 4 := one_le_pow₀ hOneLeT
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left hOneLeFourthPow hB,
      mul_le_mul_of_nonneg_left hCubeLower (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans hScaledPowLeJ) hJNonneg
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma scaled_error_sum_le {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (hLim3 : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have htPos : 0 < t := by linarith
  have hLNonneg8 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg htPos.le 11]
  have hTraceTermUpper : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) hTraceTermUpper
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hLNonneg8))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem bounded_tower_approximation : boundedTowerApproximation := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, hLim3, hAuxBound⟩ := good_system_error_bounds S b C J t hN hB
  have hSuccNLeT : (n : ℝ) + 1 ≤ t := by linarith [hB.htLarge.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htGeTwenty : 20 ≤ t := by linarith [hB.htLarge.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hOneLeT : 1 ≤ t := by linarith
  have hPowMono {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ hOneLeT h
  have htPowLeJ : t ^ (10 * (b + 30)) ≤ J := hB.hPowB
  have hb20 : 20 ≤ b := hB.hbLarge
  have hJLarge2 : 400 ≤ J := by nlinarith [(hPowMono (by omega : 2 ≤ 10 * (b + 30))).trans htPowLeJ]
  have hJPos : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with hLEq
  have htPowLeL : t ^ b ≤ L := by rw [hLEq, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [hLEq, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.liftStepRadius⌉₊ + 1 ≤ ⌈t ^ 3 * (S.liftStepRadius : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := total_step_count_bound htGeTwenty hK hN.liftStepRadius_le
  have hStepCountLeQuarterRoot : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.liftStepRadius : ℝ)⌉₊ + 1) ≤ S.quarterRootScale := by
    rw [hN.quarterRootScale]; exact Nat.le_floor (hKr.trans (step_power_le_quarter_power hOneLeT htPowLeJ))
  have hQuarterRootSqLeJ : (S.quarterRootScale : ℝ) ^ 2 ≤ J := sq_le_of_le_quarter_power hJPos.le S.oneLeQuarterRootScale
    (by rw [hN.quarterRootScale]; exact Nat.floor_le (Real.rpow_nonneg hJPos.le _))
  obtain ⟨hProbabilityPowSumLe, hProbabilityPowUpper⟩ := probability_power_bounds (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg hJPos.le _)
  have hMismatchSumNonneg : 0 ≤ S.sampleMismatchBound + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.sampleMismatchBound.1, le_max_right π 0, Real.rpow_nonneg hJPos.le (-1 / 3 : ℝ)]
  have hMismatchSumUpper : S.sampleMismatchBound + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.sampleMismatchBound.2]
  obtain ⟨y, hFiniteBasic, hIntegerStep, hD, hTowerApprox⟩ := exists_weighted_tower_approx S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr hStepCountLeQuarterRoot (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : weightedErrorBound S z a ≤
      (1 + 3 / √t) * ∑ α, weightedLevelMass n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [degree_bound_eq_weighted_mass, hN.relativeLiftDegreeError_eq, add_assoc]
    gcongr
    exact degree_remainder_bound htGeTwenty ((hPowMono hb20).trans htPowLeL) hJPos.le hN.degreeBudget.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.degreeEstimateConstant hQuarterRootSqLeJ
  have hM : ∑ α, weightedLevelMass n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [weighted_mass_eq_sum]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.kappaBounds.2.1.trans hN.kappaBounds.2.2.2) S.kappaNonneg
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : weightedErrorBound S z a ≤ J ^ 3 / 2 := by
    have hLUpper : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) hOneLeT]
    have hPowProductLeJ : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (hPowMono (by omega)).trans htPowLeJ
    exact hbound.trans (total_degree_le_half_cube htGeTwenty (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) hLUpper hPowProductLeJ hJLarge2)
  refine ⟨y, hFiniteBasic, hIntegerStep.mono (Nat.le_floor hKr), ⟨hFiniteBasic, hIntegerStep.mono hStepCountLeQuarterRoot, ?_⟩,
    hD.trans hbound, approx_mono S Z _ y _ _ _ _ _ _ hTowerApprox ?_ le_rfl ?_⟩
  · rw [hN.cutoffAt]; linarith [pow_pos hJPos 3]
  · have hNegPowLeOne : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact scaled_error_sum_le htGeTwenty ((hPowMono (by omega)).trans htPowLeL) ha0 (Nat.cast_nonneg _) hK hN.liftReductionError_le
      (hAuxBound _ hMismatchSumNonneg hMismatchSumUpper)
      (hLim3.trans (by linarith [hNegPowLeOne]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos hJPos 2]

end ArithBounds.TowerApproximation2
