/- Reading edition
Combines averaging over parameters, projection distance estimates and injective point
selections to prove an energy decrement step, producing a new approximant with smaller
squared norm valid for most good primes.
-/

module

public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.PrimeCoordinates.T.TowerLineEvaluationAndHeightTransfer
import P.PrimeCoordinates.F.FiniteAveragingAndPrimeFactorBound
import P.PrimeCoordinates.S.SubconeProjectionAndCenteringBounds
import P.PrimeCoordinates.F.ForwardStepGridAndOrbitEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone ForwardStep

theorem ForMostGoodPrimes.exists_good_parameter {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PowerOfTwoConstraints C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : ForMostGoodPrimes ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ ForMostGoodPrimes (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PowerOfTwoConstraints C₀ J)
  set good : Finset (PowerOfTwoConstraints C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine InfiniteDepthScaling.markov_card_gt_le _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have weightClass_count_bound : ForMostGoodPrimes ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine of_finset_sum _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PowerOfTwoConstraints.card_le_pow_two_of_fixed_squares good
  exact (weightClass_count_bound.conj2 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dist_proj_le_of_lift (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) → dist G (stabilizerProj B.Y G) ≤ 3 * s.invLogPow a := by
  filter_upwards [dist_le_reduced_dist_mostPrimes hA h₀ 1, eventually_integerLift_sizeParams n (le_trans (by norm_num) h₀), SizeParams.hat, eventually_goodPrimeCount_pos h₀, eventually_invLambda_le_invLogPow 1 a,
    eventually_invPowers_pos_antitone, eventually_le_log 4, eventually_mul_log_pow_le_lambda 2 1, eventually_mul_lambda_pow_le_J 1 c, eventually_le_J 1] with s hd eventually_sizeParams_of_large_radius hat hP invLambdaPow invLogPow ht hl hIndexJ hJ₁ 𝒮 j hj B G hG
  have size : s.base_proof n C₀ ≤ s.budget n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have exists_uniform_multiplier_of_lifts : Uniform2 B.Y := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget ..) (s.two_le_budget ..))).2.1
  have hUniformMul := eventually_sizeParams_of_large_radius _ B.Y size exists_uniform_multiplier_of_lifts
  refine dist_proj_le_of_stabilizer_bound B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.up_symmetric j hj.le).eqv) hUniformMul.1 g
  rw [show rename2 g (lift2 B.Y) = lift2 (rename2 g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have hInvLogQuarter : s.invLogPow a ≤ 1 / 4 := (invLogPow.2.1 ha).trans (by rw [Sc.invLogPow, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.conj2 hG.lift).conj2 read).exists_growth_data_of_samples (by linarith) hP
  obtain ⟨E, hE⟩ := hat hUniformMul p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.restrictValue p.1 (g • G)) (A.restrictValue p.1 G) ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem norm_proj_sq_le {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mean2 = 0) (hG : G.mean2 = 0) (hKey3 : dist y (stabilizerProj B.X y) ≤ κ)
    (hGEvalZero : dist G (stabilizerProj B.Y G) ≤ ε) (off : ∃ I, SupportedOn I G ∧ digitIndex q B.hXLoc ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 u (stabilizerProj B.Y G)) (hu : |u.mean2| ≤ κ) (hκ : κ ≤ 1) (hm : norm2 y + ϱ * norm2 G + 1 ≤ m) :
    norm2 (stabilizerProj B.X u) ^ 2 ≤ norm2 y ^ 2 - (norm2 z₀ ^ 2 - norm2 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts hq hq')).2.2
  have kappa : 0 ≤ κ := dist_nonneg.trans hz
  have rho5 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨hBase5, hSpanMem⟩ := stabilizer_fixed_closed_subcone (X := A.M.F) B.X
  obtain ⟨hFixedCone, hBoxLow⟩ := stabilizer_fixed_closed_subcone (X := A.M.F) B.Y
  have trace_zero_on_real_span : ∀ x : A.M.F, pairing2 x (stabilizerProj B.X y) = 0 → |pairing2 x y| ≤ norm2 x * κ := fun x hx => by
    simpa [hx] using (abs_inner_sub_le_norm_mul_dist x y (stabilizerProj B.X y)).trans (mul_le_mul_of_nonneg_left hKey3 (normOf_nonneg x))
  have hYAlgOfSize : |pairing2 G y| ≤ norm2 G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact trace_zero_on_real_span G (gram_eq_zero_of_disjoint_support (Finset.disjoint_singleton_right.2 hX) (polar_of_firstMoment_eq_zero hG) hI
      (stabilizer_proj_supported_on (coord_dependsOn_singleton q B.hXLoc) y))
  have hTraceZero2 := trace_zero_on_real_span _ (gram_eq_zero_of_indep indep.symm (polar_of_firstMoment_eq_zero (firstMoment_stabilizerProj_eq_zero B.Y hG)) (fixed_proj _ _) (fixed_proj _ _))
  have hPythag : norm2 (stabilizerProj B.Y G) ^ 2 = norm2 G ^ 2 - dist G (stabilizerProj B.Y G) ^ 2 := norm_proj_sq_eq_sub_dist_sq hFixedCone hBoxLow G
  have short : norm2 (stabilizerProj B.Y G) ≤ norm2 G := norm_proj_le hFixedCone hBoxLow G
  have low : ϱ * norm2 (stabilizerProj B.Y G) ^ 2 - 2 * κ * norm2 (stabilizerProj B.Y G) ≤ pairing2 u (stabilizerProj B.Y G) := by
    have self : pairing2 G (stabilizerProj B.Y G) = norm2 (stabilizerProj B.Y G) ^ 2 := (subcone_projection_estimates hFixedCone hBoxLow G).2.1
    have box := inner_box_left_of_compatible (stabilizerProj B.Y G) y (ϱ • G)
    have profile_le_add_abs := (inner_sub_le_norm_mul_dist (stabilizerProj B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (normOf_nonneg _))
    rw [inner_smul_right2, inner_comm _ G, self] at box
    rw [inner_comm _ z₀] at profile_le_add_abs
    linarith [(abs_le.1 hTraceZero2).1]
  have hProjNormSq : _ ≤ norm2 (stabilizerProj B.Y u) ^ 2 := norm_proj_sq_lower_of_gram hFixedCone hBoxLow (fixed_proj B.Y G) rho5 (by positivity) low
  have split : norm2 (stabilizerProj B.X u) ^ 2 + norm2 (stabilizerProj B.Y u) ^ 2 ≤ norm2 u ^ 2 + norm2 (fixedProj u) ^ 2 :=
    eq_zero_of_zsmul_eq_zero globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 hBase5 hSpanMem hFixedCone hBoxLow (fun x hx => by
      rw [show CompleteCATZeroSpace.proj _ x = fixedProj x from stabilizer_proj_eq_fixed_of_indep indep hx]
      exact (subcone_projection_estimates globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 x).1) u
  have inv : norm2 (fixedProj u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) ((norm_global_proj_le_add_dist u).trans hu) 2
  have hNormBoxSq := normOf_box_sq y (ϱ • G)
  have hNormBoxLe := norm_box_le_add y (ϱ • G)
  rw [normOf_smul] at hNormBoxSq hNormBoxLe
  rw [inner_smul_right2, inner_comm y] at hNormBoxSq
  have up : norm2 z₀ ^ 2 ≤ (norm2 (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (normOf_nonneg _) ((norm_le_norm_add_dist _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (stabilizerProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hGEvalZero 2
  have y₀ := normOf_nonneg y
  have G₀ : 0 ≤ ϱ * norm2 G := mul_nonneg rho5 (normOf_nonneg G)
  have e₁ : κ * (ϱ * norm2 (stabilizerProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * norm2 (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * pairing2 G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hYAlgOfSize).2 rho5
    have : κ * (ϱ * norm2 G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [hPythag] at hProjNormSq
  linarith
omit hA in
private theorem exists_injective_selection : ∀ᶠ s : Sc in scaleFilter, ∀ (r : ℕ) (z : Fin (s.floorJPower C₀ + 1) → A.M.F)
    (err : PowerOfTwoConstraints C₀ s.J → (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    (∀ i, IsDiscreteBounded (z i) (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (castSuccIndex ℚ ∘ σ) ∧
      norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
        (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤ 1 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) ∧
        ∀ v, castSuccIndex (algClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [eventually_forward_sample_bounds h₀, eventually_le_lambda 11, eventually_goodPrimeCount_pos h₀, eventually_invPowers_pos_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_cut_weight l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (castSuccIndex ℚ : Fin (s.floorJPower C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have clippedFloor : 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ≤ 5 * s.invLambdaPow 12 :=
    calc 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 = 5 * (s.exceptionRateNNReal 16 * (r * s.exceptionRateNNReal 16)) := by ring
      _ ≤ 5 * (s.exceptionRateNNReal 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.invLambdaPow 12 := by rw [coe_cut_weight l₀.le, exceptionRate_add_mul_pow l₀ 12 4]
  have swapSupport := (expected_sample_defect_le A.mass pos (fiber_bound_of_injective inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans clippedFloor
  have low : ∀ σ, -s.lam ^ 8 ≤ norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
      (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) +
      chartDegreeWeight A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ := fun σ => by
    have : (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)).trans
        (mul_le_mul (((hz i).2.norm_le_of_boundedBy A.mass).1.trans hr) (((sample_filtration_bounded A.mass σ _).norm_le_of_boundedBy A.mass).1.trans hr)
          (normOf_nonneg _) (by positivity))
    linarith [sample_correction_nonneg A.mass (ν := castSuccIndex ℚ) (ϑ := s.exceptionRateNNReal 16) (z := z) σ,
      sq_nonneg (norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0))]
  have mean : ∀ p : PowerOfTwoConstraints C₀ s.J, (𝔼 σ, (err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ)) ≤ 6 * s.invLambdaPow 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hExpectLe : (𝔼 σ : Fin (2 * r) → Fin (s.floorJPower C₀ + 1), badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ) ≤ _ :=
      expected_badSampleIndicator_le (fiber_bound_cast_succ (K := algClosureZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.invLambdaPow 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.invLambdaPow 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.invLambdaPow; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans clippedFloor, hExpectLe.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := ForMostGoodPrimes.exists_good_parameter _ (fun σ p => err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (badSampleIndicator_nonneg σ))) swapSupport (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (ForMostGoodPrimes.of_forall2 le_rfl mean)
  have t₁ : s.invLambdaPow 12 * s.lam ^ 11 = s.invLambdaPow 1 := exceptionRate_add_mul_pow l₀ 1 11
  have t₂ : s.invLambdaPow 1 * s.lam = 1 := by rw [Sc.invLambdaPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.invLambdaPow 12 ≤ s.invLambdaPow 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.invLambdaPow 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.invLambdaPow 12 + (5 * s.invLambdaPow 12 + s.lam ^ 8) / s.lam ^ 11) / s.invLambdaPow 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.invLambdaPow 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : ForMostGoodPrimes (s.invLambdaPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) ∧
      ∀ v, castSuccIndex (algClosureZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [badSampleIndicator_nonneg (ν := castSuccIndex (algClosureZMod p.1)) σ], good_sample_of_indicator_lt_one (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.exists_growth_data_of_samples (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [sample_correction_nonneg A.mass (ν := castSuccIndex ℚ) (ϑ := s.exceptionRateNNReal 16) (z := z) σ]
omit hA in
private theorem exists_shadow_approx2 (a' : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), OffCoordinateLift d 𝒮 B G ς D' → SumProductState d 𝒮 B y R D ε →
    GridApproximation d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → norm2 y ≤ 2 * s.t * s.lam → (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PowerOfTwoConstraints C₀ s.J → (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2) ∧ ForMostGoodPrimes (ε + ς + s.invLambdaPow 16) fun p =>
        IsBoundedBy (u p) (R + 2 * s.lam * s.t) ∧
        TaggedSlotIndex (𝒮 p).T j (ε * s.lam + s.invLogPow a' * s.lam) (orbitExtension B.X (stabilizerProj B.X (u p))) ∧
        ∀ σ, Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) →
          dist (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • A.restrictValue p.1 z₀) σ 0)
            ((𝒮 p).shiftIncrement (u p)) ≤ √(err p σ) + (ε * s.lam + upperScaleNN s.etaOfScale s.lam * ς + 3 * s.invLambdaPow 16) + 1 := by
  classical
  filter_upwards [eventually_box_interpolation_bound n h₀ a', eventually_le_log 3, eventually_le_lambda 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨badLocus, card, good⟩ := (hy.shadow.conj2 hG.lift).conj2 hz.red
  have one : ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ badLocus →
        IsBoundedBy u (R + 2 * s.lam * s.t) ∧ TaggedSlotIndex (𝒮 p).T j (ε * s.lam + s.invLogPow a' * s.lam) (orbitExtension B.X (stabilizerProj B.X u)) ∧
        ∀ σ, Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) →
          dist (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • A.restrictValue p.1 z₀) σ 0)
            ((𝒮 p).shiftIncrement u) ≤ √(err σ) + (ε * s.lam + upperScaleNN s.etaOfScale s.lam * ς + 3 * s.invLambdaPow 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ badLocus
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, controlled_approx_of_same_point⟩, lift⟩, red⟩ := good p hp
    have size : norm2 (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := norm_le_norm_add_dist ((𝒮 p).shiftIncrement (yo B.X)) (A.restrictValue p.1 y)
      rw [((𝒮 p).pushforward_firstMoment_and_norm _).2, (degree_reduce p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + upperScaleNN s.etaOfScale s.lam * ς + 3 * s.invLambdaPow 16) r (A.restrictValue p.1 z₀) sh range size hz.low hr
      ((reduce_range_and_grid p.1).2 hz.clippedFloor) fun E hE => by
        have box := dist_box_eq_of_compatible (A.restrictValue p.1 y) (upperScaleNN s.etaOfScale s.lam • A.restrictValue p.1 G) ((𝒮 p).shiftIncrement (yo B.X))
          (upperScaleNN s.etaOfScale s.lam • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_smul] at box
        rw [(𝒮 p).pushforward_add, (𝒮 p).pushforward_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (upperScaleNN s.etaOfScale s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, badLocus, card, e₂⟩
private theorem norm_sq_decrement (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) →
    SumProductState d 𝒮 B y R D ε → GridApproximation d C₀ s y G R D' r z₀ → norm2 y ≤ 2 * s.t * s.lam → norm2 u ≤ s.lam ^ 4 →
    u.mean2 = z₀.mean2 → pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 u (stabilizerProj B.Y G) → dist y' (stabilizerProj B.X u.center2) ≤ s.invLambdaPow 16 →
    Ψ ≤ norm2 z₀ ^ 2 - norm2 u ^ 2 + 2 → norm2 y' ^ 2 ≤ norm2 y ^ 2 - Ψ + 40 * s.invLogPow a * s.lam ^ 2 := by
  filter_upwards [dist_proj_le_of_lift hA h₀ a c ha, eventually_le_log 3, eventually_mul_log_pow_le_lambda 140 1, eventually_le_lambda 10, eventually_one_le_invLogPow_mul_lambda a, eventually_invPowers_pos_antitone]
    with s offCoordinateLift_of_bounded_lifts ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos controlled_approx_of_same_point hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := upperScaleNN_le_two_mul l₀.le (by linarith)
  have t₁ : s.invLambdaPow 1 * s.lam = 1 := by rw [Sc.invLambdaPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.invLambdaPow 2 * s.lam = s.invLambdaPow 1 := by simpa using exceptionRate_add_mul_pow l₀ 1 1
  have t₃ : s.invLambdaPow 3 * s.lam = s.invLambdaPow 2 := by simpa using exceptionRate_add_mul_pow l₀ 2 1
  have t₄ : s.invLambdaPow 16 ≤ s.invLambdaPow 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.invLambdaPow 16 * s.lam ^ 4 ≤ s.invLambdaPow 1 := (exceptionRate_add_mul_pow l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiRate := anti.2.2.1 16
  have hRateLeTenth : 10 * s.invLambdaPow 1 ≤ 1 := by nlinarith
  have clippedFloor : 3 * s.invLambdaPow 16 ≤ s.invLambdaPow 2 := by nlinarith
  have hGBound : norm2 G ≤ s.t + 1 := (hG.rat.range.norm_le_of_boundedBy A.mass).1
  have total : norm2 y + upperScaleNN s.etaOfScale s.lam * norm2 G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ hGBound (normOf_nonneg G) (by positivity)
    nlinarith
  have distancePotential := norm_proj_sq_le B (s.two_le_budget ..) (s.two_le_budget ..) hy.rat.mean hG.rat.mean hy.hDist2 (offCoordinateLift_of_bounded_lifts 𝒮 j hj B G hG)
    hG.off (hz.controlled_approx_of_same_point.trans clippedFloor) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.invLambdaPow 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.invLambdaPow 2 * (7 * s.t * s.lam) = s.invLambdaPow 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.invLambdaPow 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (upperScaleNN s.etaOfScale s.lam : ℝ) ^ 2 * (3 * s.invLogPow a) ^ 2 ≤ 36 * s.invLogPow a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (upperScaleNN s.etaOfScale s.lam : ℝ) ^ 2 * (9 * s.invLogPow a * s.invLogPow a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.invLogPow a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.invLogPow a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.invLogPow a * s.lam ^ 2 := by nlinarith
  have close : norm2 y' ≤ norm2 (stabilizerProj B.X u) + 3 * s.invLambdaPow 16 := by
    have h₁ := (dist_stabilizerProj_le B.X u.center2 u).trans_eq (dist_centered_eq_abs_first_moment u)
    rw [mean] at h₁
    linarith [norm_le_norm_add_dist y' (stabilizerProj B.X u.center2), norm_le_norm_add_dist (stabilizerProj B.X u.center2) (stabilizerProj B.X u), hz.mean]
  have short : norm2 (stabilizerProj B.X u) ≤ s.lam ^ 4 := (norm_proj_le (stabilizer_fixed_closed_subcone B.X).1 (stabilizer_fixed_closed_subcone B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (normOf_nonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiRate.le
  have e₆ : s.invLambdaPow 16 * s.invLambdaPow 16 ≤ s.invLambdaPow 1 * s.invLambdaPow 1 :=
    mul_self_le_mul_self hAntiRate.le (anti.2.2.2 (by norm_num))
  have e₇ : s.invLambdaPow 1 * (10 * s.invLambdaPow 1) ≤ s.invLambdaPow 1 * 1 := by gcongr
  linarith
theorem exists_energy_decrement (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F) (R D ε : ℝ), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) → SumProductState d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → norm2 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ SumProductState d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.invLogPow a') ∧
      norm2 y' ^ 2 ≤ norm2 y ^ 2 - Ψ + s.invLogPow a' * s.lam ^ 2 ∧ HasLabelSymmetry B y G (s.invLogPow a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := exists_grid_approximation hA h₀ c
  obtain ⟨C₂, proj⟩ := exists_rational_projection_approx (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, exists_shadow_approx2 (d := d) (n := n) h₀ a', exists_injective_selection (A := A) h₀, orbit_interpolation_degree_reduction hA h₀,
    norm_sq_decrement (n := n) hA h₀ (a' + 1) c (by omega), eventually_forward_sample_bounds h₀, eventually_le_log 2, eventually_mul_log_pow_le_lambda 4 1, eventually_le_lambda 10, eventually_mul_lambda_pow_le_J 3 (C₁ + 42),
    eventually_le_J 2, eventually_invPowers_pos_antitone, eventually_log_power_absorption 40 0 a', eventually_one_le_invLogPow_mul_lambda (a' + 1), eventually_invLambda_le_invLogPow 4 (a' + 1)]
    with s label proj exists_shadow_approx nodes hReduction7 drop sizes ht hl hl' hIndexJ hJ' anti invLogPow one invLambdaPow
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have scale2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_cut_weight l₀.le]; exact anti.2.2.1 16
  have hRateLeTenth : ∀ k, 1 ≤ k → s.invLambdaPow k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.invLambdaPow, pow_one, one_div]; gcongr)
  have hRateMono := hRateLeTenth 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at invLogPow hl
  have hAntiPos := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.exceptionRateNNReal 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, scale2 (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := exists_shadow_approx 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (action_preserves_bounds_and_grid _).2 hz.clippedFloor) e₀ e₁
  have c₁ := scale2 (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := scale2 (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := hReduction7 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.clippedFloor hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := orbit_interpolation_estimate (W := A.toEquivariantModel) (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mean2 = z₀.mean2 := first_moment_sample_of_step_val_eq A.mass pos inj z₀ hz.clippedFloor (fun i a => A.hActDim _ _ _) 0
  have small : |(ξ 0).mean2| ≤ 2 * s.invLambdaPow 16 := mean ▸ hz.mean
  have range : IsBoundedBy (ξ 0) (r * s.exceptionRateNNReal 16) := sample_filtration_bounded A.mass σ 0
  obtain ⟨y', rat, controlled_approx_of_same_point, lift⟩ := proj 𝒮 B.X (ξ 0).center2 _ _ uo ⟨_, coord_dependsOn_singleton _ _⟩ (IsRat.center2 hA fin range)
    (by linarith [scale2 (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.floorJPower C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (castSuccIndex ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, scale2 (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), scale2 (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CompleteCATZeroSpace.dist_proj_le ((stabilizer_fixed_closed_subcone B.X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.X).2) y' (fixed_proj B.X _)).trans
      (controlled_approx_of_same_point.trans (anti.2.2.2 (by norm_num)))
  ·
    have exists_uniform_multiplier_of_lifts : Uniform2 B.X := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget ..) (s.two_le_budget ..))).1
    refine (((shadow.conj2 good).conj2 red).conj2 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (orbit_extension_eqv_and_base exists_uniform_multiplier_of_lifts (fixed_proj B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabilizerProj B.X).mono (by linarith)
    have d₁ := (lipschitz_reduce p.1 (ξ 0).center2 (ξ 0)).trans_eq (dist_centered_eq_abs_first_moment _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have hTri : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hMulLe4 := mul_le_mul_of_nonneg_right (upperScaleNN_le_two_mul l₀.le (by linarith)) hAntiPos.le
    have denSix := mul_le_mul_of_nonneg_right invLogPow l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hRateLeTenth 21 (by norm_num)]
  ·
    have product : pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 (ξ 0) (stabilizerProj B.Y G) :=
      gram_le_sample_of_step_gram_eq A.mass pos inj z₀ _ hz.clippedFloor (fun i a => by
        rw [indicator_step_smul, ← inner_smul_smul2 (B.g (i + 1)) (Filtration2.indicator2 (z₀.step a)), fixed_proj B.Y G _ (B.fixCoord _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.norm_le_of_boundedBy A.mass).1.trans hr') mean product
      controlled_approx_of_same_point (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right invLogPow (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.conj2 red).conj2 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have unmatched_card_bound_of_mixing : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, scale2 (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := prime_orbit_displacement_le p.1 unmatched_card_bound_of_mixing (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.restrictValue p.1 z₀) (A.restrictValue p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.restrictValue p.1 z₀)]
    linarith [hRateLeTenth 21 (by norm_num)]

end AuxiliaryTheory.PrimeCoordinates
