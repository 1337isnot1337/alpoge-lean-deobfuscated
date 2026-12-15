/- Reading edition
Combines averaging over finite choices with estimates holding for most good primes, bounds
projection distances and squared norms, and proves an energy decrement step for admissible
configurations along the scale filter.
-/

module

public import P.PrimeCoordinates.S.ScaleFilterRationalApproximationGoalsPart2
public import P.PrimeCoordinates.T.TowerEvaluationAndBoxInterpolationPart2
import P.PrimeCoordinates.A.AveragingAndPrimeFactorBounds
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximationPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone ForwardStep

theorem ForMostGoodPrimes.exists_good_parameter {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → PowerOfTwoConstraints C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : ForMostGoodPrimes ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ ForMostGoodPrimes (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PowerOfTwoConstraints C₀ J)
  set good := Finset.univ.filter fun p : PowerOfTwoConstraints C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have hWitness : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := InfiniteDepthScaling.markov_card_gt_le good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) hWitness
  refine ((ForMostGoodPrimes.of_exceptional_finset (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).conj2
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact PowerOfTwoConstraints.card_le_pow_two_of_fixed_squares good
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dist_proj_le_of_lift (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) → dist G (stabilizerProj B.Y G) ≤ 3 *
        s.invLogPow a := by
  filter_upwards [dist_le_reduced_dist_mostPrimes hA h₀ 1, eventually_integerLift_sizeParams n (C₀ := C₀) (by omega), SizeParams.hat, eventually_goodPrimeCount_pos h₀,
      eventually_mul_log_pow_le_lambda 2 1,
    eventually_mul_lambda_pow_le_J 1 c, eventually_le_J 1, eventually_le_log 4, eventually_invLambda_le_invLogPow 1 a, eventually_invPowers_pos_antitone] with s controlled_approx_of_same_point eventually_sizeParams_of_large_radius hat goodPrimeCount hl hIndexJ hJ₁ ht invLambdaPow
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))).2.1
  have hYBound := eventually_sizeParams_of_large_radius _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.invLogPow a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.invLogPow, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine dist_proj_le_of_stabilizer_bound B.Y G fun g hg => ?_
  have keep : rename2 g (lift2 B.Y) = lift2 B.Y := by rw [show rename2 g (lift2 B.Y) = lift2 (rename2 g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.up_symmetric j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.conj2 hG.lift).conj2 (controlled_approx_of_same_point _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).exists_of_lt_one
    (by linarith) goodPrimeCount
  obtain ⟨E, hE⟩ := hat hYBound p
  linarith [dist_triangle_right (A.restrictValue p.1 (g • G)) (A.restrictValue p.1 G) ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem norm_proj_sq_le {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mean2 = 0) (hG : G.mean2 = 0) (hDistY5 : dist y (stabilizerProj B.X y) ≤ κ)
    (hDistG : dist G (stabilizerProj B.Y G) ≤ ε) (off : ∃ I, SupportedOn I G ∧ digitIndex q B.firstIndex ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : pairing2 z₀ (stabilizerProj B.Y G) ≤ pairing2 u (stabilizerProj B.Y G)) (hu : |u.mean2| ≤ κ) (hκ : κ ≤ 1) (hm : norm2 y + ϱ *
        norm2 G + 1 ≤ m) :
    norm2 (stabilizerProj B.X u) ^ 2 ≤ norm2 y ^ 2 - (norm2 z₀ ^ 2 - norm2 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts hq hq')
  obtain ⟨I, hI, hOff⟩ := off
  have hKappaNonneg : 0 ≤ κ := (abs_nonneg _).trans hu
  have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.2
  have hStabX := stabilizer_fixed_closed_subcone (X := A.M.F) B.X
  have hStabY := stabilizer_fixed_closed_subcone (X := A.M.F) B.Y
  have c₀ := globally_fixed_closed_subcone (X := A.M.F)
  set g := stabilizerProj B.Y G
  have rename_invariant : Invariant2 B.Y g := (subcone_projection_estimates hStabY.1 hStabY.2 G).1
  have hGramEq : pairing2 G g = norm2 g ^ 2 := (subcone_projection_estimates hStabY.1 hStabY.2 G).2.1
  have hN : InFixedPolar (stabilizerProj B.X y) := polar_of_mean_zero_of_dimensionProduct A.prod (firstMoment_stabilizerProj_eq_zero B.X hy)
  have i₀ : pairing2 (stabilizerProj B.X y) g = 0 := by
    simpa using (indep_product_formulas ind hN (x' := 0) (y := 0) (fun p _ => (gram_zero_left4 p).le)
        (by simpa using hN)
      (fixed_proj B.X y) hStabX.1.zero hStabY.1.zero rename_invariant).2.1
  have i₁ : pairing2 (stabilizerProj B.X y) G = 0 :=
    gram_eq_zero_of_disjoint_support (Finset.disjoint_singleton_left.2 hOff) hN (stabilizer_proj_supported_on (coord_dependsOn_singleton q B.firstIndex) y) hI
  have split : norm2 (stabilizerProj B.X u) ^ 2 + norm2 (stabilizerProj B.Y u) ^ 2 ≤ norm2 u ^ 2 + norm2 (fixedProj u) ^ 2 :=
    eq_zero_of_zsmul_eq_zero c₀.1 c₀.2 hStabX.1 hStabX.2 hStabY.1 hStabY.2 (fun v hWitness => by
      change stabilizerProj B.X v ∈ _
      rw [stabilizer_proj_eq_fixed_of_indep ind hWitness]
      exact (subcone_projection_estimates c₀.1 c₀.2 v).1) u
  have p₀ : norm2 (fixedProj u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) ((norm_global_proj_le_add_dist u).trans hu) 2
  have hNormG := normOf_nonneg g
  have d₁ := inner_sub_le_norm_mul_dist g (y ⊞₂ ϱ • G) z₀
  have d₂ := inner_sub_le_norm_mul_dist g (stabilizerProj B.X y) y
  have d₃ := inner_box_left_of_compatible g y (ϱ • G)
  rw [inner_smul_right2, inner_comm g G, hGramEq] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * norm2 g ^ 2 - 2 * κ * norm2 g ≤ pairing2 u g := by
    linarith [inner_comm g z₀, inner_comm g (stabilizerProj B.X y), mul_le_mul_of_nonneg_left hz hNormG,
      mul_le_mul_of_nonneg_left hDistY5 hNormG]
  have sq : (ϱ : ℝ) ^ 2 * norm2 g ^ 2 - 2 * (2 * κ) * ϱ * norm2 g ≤ norm2 (stabilizerProj B.Y u) ^ 2 :=
    norm_proj_sq_lower_of_gram hStabY.1 hStabY.2 rename_invariant hRhoNonneg (by linarith) low
  have hNormSqEq : (ϱ : ℝ) ^ 2 * norm2 g ^ 2 = ϱ ^ 2 * norm2 G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show norm2 g ^ 2 = norm2 G ^ 2 - dist G g ^ 2 from norm_proj_sq_eq_sub_dist_sq hStabY.1 hStabY.2 G]
    ring
  have hDist := normOf_box_sq y (ϱ • G)
  rw [normOf_smul, inner_smul_right2] at hDist
  have hGramLe : pairing2 y G ≤ κ * norm2 G := by
    linarith [inner_sub_le_norm_mul_dist G y (stabilizerProj B.X y), inner_comm G y, inner_comm G (stabilizerProj B.X y),
      mul_le_mul_of_nonneg_left hDistY5 (normOf_nonneg G)]
  have hNormAddLe : norm2 (y ⊞₂ ϱ • G) ≤ norm2 y + ϱ * norm2 G := (norm_box_le_add y _).trans_eq (by rw [normOf_smul])
  have hSqLe := pow_le_pow_left₀ (normOf_nonneg _)
    (show norm2 z₀ ≤ norm2 (y ⊞₂ ϱ • G) + κ by linarith [norm_le_norm_add_dist z₀ (y ⊞₂ ϱ • G)]) 2
  have hScaledNormLe : (ϱ : ℝ) * norm2 g ≤ ϱ * norm2 G := mul_le_mul_of_nonneg_left (norm_proj_le hStabY.1 hStabY.2 G) hRhoNonneg
  have m₁ : 1 ≤ m := by linarith [normOf_nonneg y, mul_nonneg hRhoNonneg (normOf_nonneg G)]
  have t₁ : ϱ * norm2 G ≤ m := by linarith [normOf_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left (hScaledNormLe.trans t₁) hKappaNonneg, mul_le_mul_of_nonneg_left t₁ hKappaNonneg,
    mul_le_mul_of_nonneg_left (hNormAddLe.trans (show norm2 y + ϱ * norm2 G ≤ m by linarith)) hKappaNonneg,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) hKappaNonneg,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hDistG 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left hGramLe (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg hKappaNonneg
        (zero_le_one.trans m₁)]
omit hA in
private theorem exists_injective_selection : ∀ᶠ s : Sc in scaleFilter, ∀ (r : ℕ) (z : Fin (s.floorJPower C₀ + 1) → A.M.F)
    (err : PowerOfTwoConstraints C₀ s.J → (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ), (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    (∀ i, IsDiscreteBounded (z i) (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (castSuccIndex ℚ ∘ σ) ∧
      norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
        (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤ 1 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) ∧
        ∀ v, castSuccIndex (algClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [eventually_forward_sample_bounds h₀, eventually_le_lambda 100, eventually_invPowers_pos_antitone] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, hSize, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have exceptionRateNNReal : (s.exceptionRateNNReal 16 : ℝ) = x ^ 16 := by rw [hx]; exact coe_cut_weight l₀.le 16
  have hRXTwenty : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [exceptionRateNNReal, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hRXTwenty
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have hXTwelve := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have hMulLe46 : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [exceptionRateNNReal]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := fiber_bound_of_injective (ν := castSuccIndex ℚ) (ι := Fin (s.floorJPower C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [castSuccIndex] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.floorJPower C₀ + 1 := by positivity
  have hRatePos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, exceptionRateNNReal]; positivity
  have lo := expected_sample_defect_le A.mass hRatePos hν (by rw [mul_one_div, div_le_one N₀]; exact hSize) hz
  have hBound := GenericFiberSampling.expect_badLocus_le hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0) ^ 2 -
        (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) +
        chartDegreeWeight A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ + GenericFiberSampling.badLocus (castSuccIndex ℚ) σ := ⟨_, fun _ => rfl⟩
  have badFamily : ∀ σ : Fin (2 * r) → Fin (s.floorJPower C₀ + 1), 0 ≤ GenericFiberSampling.badLocus (castSuccIndex ℚ) σ := fun σ => by
    unfold GenericFiberSampling.badLocus; split_ifs <;> norm_num
  have hMassBound := fun σ => sample_correction_nonneg A.mass (ν := castSuccIndex ℚ) (ϑ := s.exceptionRateNNReal 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.exceptionRateNNReal 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, pairing2 (z i) (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ (castSuccIndex ℚ i))) ≤
        ((r : ℝ) * s.exceptionRateNNReal 16) * ((r : ℝ) * s.exceptionRateNNReal 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans
        (mul_le_mul ((hz i).2.norm_le_of_boundedBy A.mass).1 (GenericFiberSampling.norm_genericFiberPoint_le A.mass σ _) (normOf_nonneg _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (norm2 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r z σ 0)), hMassBound σ, badFamily σ]
  have hExpectLe2 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.floorJPower C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : ForMostGoodPrimes 0 fun p => (𝔼 σ, (err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ)) ≤ 6 * x ^ 12 :=
    ForMostGoodPrimes.of_forall2 le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((expected_badSampleIndicator_le (ν := castSuccIndex (algClosureZMod p.1))
      (fiber_bound_cast_succ (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, hSigmaGood, hσ⟩ := ForMostGoodPrimes.exists_good_parameter f₀ (fun σ p => err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (badSampleIndicator_nonneg σ))) hExpectLe2 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at hSigmaGood
  have good : Function.Injective (castSuccIndex ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [GenericFiberSampling.genericFiberPoint_of_not_injective A.mass h, GenericFiberSampling.chartDegreeWeight_of_not_injective A.mass h, GenericFiberSampling.badLocus, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, hMassBound σ, badFamily σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * badSampleIndicator (castSuccIndex (algClosureZMod p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.invLambdaPow 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, exceptionRateNNReal,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := badSampleIndicator_nonneg (ν := castSuccIndex (algClosureZMod p.1)) σ
  exact ⟨by linarith [e₀ p σ], good_sample_of_indicator_lt_one (ν := castSuccIndex (algClosureZMod p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem exists_energy_decrement (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F) (R D ε : ℝ), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) → SumProductState d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → norm2 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ SumProductState d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.invLogPow
        a') ∧
      norm2 y' ^ 2 ≤ norm2 y ^ 2 - Ψ + s.invLogPow a' * s.lam ^ 2 ∧ HasLabelSymmetry B y G (s.invLogPow a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := exists_grid_approximation hA h₀ c
  obtain ⟨C₂, proj⟩ := exists_rational_projection_approx (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, exists_injective_selection h₀, eventually_box_interpolation_bound n h₀ a', orbit_interpolation_degree_reduction hA h₀, dist_proj_le_of_lift hA h₀
      (a' + 1) c
    (by omega), eventually_forward_sample_bounds h₀, eventually_le_log 40, eventually_mul_log_pow_le_lambda 200 1, eventually_mul_lambda_pow_le_J 1 (C₁ + C₂ + 42), eventually_le_J 4, eventually_invLambda_le_invLogPow 6 a',
    eventually_one_le_invLogPow_mul_lambda (a' + 1), eventually_log_power_absorption 40 0 a', eventually_invPowers_pos_antitone] with s label proj nodes loc hNodeBounds controlled_approx_of_same_point sizes ht
        hl hIndexJ hLZero2 hti one hE
    ⟨e₀, anti, i₀, hInvLambdaAnti⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have hInvPow : ∀ k, s.invLambdaPow k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have hMulLe46 := mul_le_mul_of_nonneg_left x₈ x₀.le
  have hInvLogPowStep : 40 * s.invLogPow (a' + 1) ≤ s.invLogPow a' := by simpa using hE
  have hMulLZero := mul_le_mul_of_nonneg_right hti l₀.le
  rw [hInvPow, pow_one, mul_assoc, xl] at hMulLZero
  have hLamMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have thresholdRight : (upperScaleNN s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := upperScaleNN_le_two_mul l₀.le (by linarith)
  have t₁ : s.invLambdaPow 1 ≤ 1 / 8000 := by rw [hInvPow, pow_one]; exact x₈
  have hInvPowLe : s.invLambdaPow 16 ≤ s.invLambdaPow 1 := hInvLambdaAnti (by norm_num)
  have hInvLambdaLe : s.invLambdaPow 21 ≤ s.invLambdaPow 1 := hInvLambdaAnti (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hRLambda : (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), hLamMono (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, hbConj⟩ := (hy.shadow.conj2 hG.lift).conj2 hz.red
  have pick : ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.floorJPower C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.exceptionRateNNReal 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      IsBoundedBy u (R + 2 * s.lam * s.t) ∧ TaggedSlotIndex (𝒮 p).T j (ε * s.lam + s.invLogPow a' * s.lam) (orbitExtension B.X (stabilizerProj
          B.X u)) ∧
        ∀ σ, Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) →
          dist (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => B.g (i + 1) • A.restrictValue p.1 z₀)
              σ 0)
            ((𝒮 p).shiftIncrement u) ≤ √(e σ) + (ε * s.lam + upperScaleNN s.etaOfScale s.lam * s.invLogPow (a' + 1) + 3 * s.invLambdaPow 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, hFlatRep, d⟩, lift⟩, red⟩ := hbConj p hp
    have n₁ := norm_le_norm_add_dist ((𝒮 p).shiftIncrement (yo B.X)) (A.restrictValue p.1 y)
    rw [((𝒮 p).pushforward_firstMoment_and_norm _).2, (degree_reduce p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + upperScaleNN s.etaOfScale s.lam * s.invLogPow (a' + 1) + 3 * s.invLambdaPow 16) r _ sh hFlatRep
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low hRLambda ((reduce_range_and_grid p.1).2 hz.clippedFloor) fun E hE => by
        rw [ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul]
        have box := dist_box_eq_of_compatible (A.restrictValue p.1 y) (upperScaleNN s.etaOfScale s.lam • A.restrictValue p.1 G) ((𝒮 p).shiftIncrement (yo B.X))
          (upperScaleNN s.etaOfScale s.lam • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_smul] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err baseOffset2 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hRLambda (fun i => (action_preserves_bounds_and_grid
      _).2 hz.clippedFloor)
    baseOffset2 e₁'
  have hC₁ := hLamMono (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := hLamMono (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, hMidStep2, fib⟩ := hNodeBounds r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.clippedFloor hRLambda
      (by nlinarith [hz.ht]) inj
  have hRatePos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_cut_weight l₀.le]; exact i₀ 16
  have hMass := first_moment_sample_of_step_val_eq A.mass (z := fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1) • z₀) hRatePos inj z₀
      hz.clippedFloor
    (fun i a => by
      have e := congrArg Filtration2.mean2 (indicator_step_smul (B.g (i + 1)) z₀ a)
      rwa [EquivariantModel.smul_eq_actOn (y := Filtration2.indicator2 (z₀.step a)), EquivariantModel.degree_actOn, Filtration2.degree_indicator,
          Filtration2.degree_indicator] at e) 0
  have hpos := gram_le_sample_of_step_gram_eq A.mass (z := fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1) • z₀) hRatePos inj z₀ (stabilizerProj
      B.Y G)
    hz.clippedFloor (fun i a => by conv_lhs => rw [indicator_step_smul, ← fixed_proj B.Y G _ (B.rename_invariant (i + 1)), inner_smul_smul2]) 0
  have hWitness := IsRat.center2 hA fin (sample_filtration_bounded A.mass σ 0)
  have hEmbed := orbit_interpolation_estimate (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at hEmbed
  set ξ := genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i : Fin (s.floorJPower C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).mean2| ≤ 2 * s.invLambdaPow 16 := by rw [hMass]; exact hz.mean
  have nu : norm2 (ξ 0) ≤ s.lam ^ 4 := (GenericFiberSampling.norm_genericFiberPoint_le A.mass σ 0).trans hRLambda
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.floorJPower C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (castSuccIndex ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, hwMem, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))).1.1 hWitness (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [hLamMono (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (CompleteCATZeroSpace.dist_proj_le ((stabilizer_fixed_closed_subcone B.X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.X).2) w (fixed_proj B.X _)).trans
      (hwMem.trans (hInvLambdaAnti (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, hLamMono (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((ForMostGoodPrimes.conj2 ⟨b, hb, sh⟩ hwP).conj2 (good.conj2 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨hFlatRep, hInner, controlled_approx_of_same_point⟩, hw'⟩, ⟨hRedFirst, hRedMid, nz⟩, hRedRest⟩ := hp
    have hProjFix : orbitExtension B.X (stabilizerProj B.X (u p)) B.X = stabilizerProj B.X (u p) := by
      unfold orbitExtension
      split_ifs with h
      exacts [fixed_proj B.X (u p) _ h.choose_spec, rfl]
    refine ⟨orbitExtension B.X (stabilizerProj B.X (u p)), by rw [add_mul]; exact hInner,
      by rw [hProjFix]; exact (IsBoundedBy.stabilizerProj B.X hFlatRep).mono (by nlinarith), ?_⟩
    rw [hProjFix]
    have d₂ := hRedRest hRedMid 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((lipschitz_reduce p.1 (ξ 0).center2 (ξ 0)).trans
      ((dist_centered_eq_abs_first_moment _).trans_le m₀)) d₂ (controlled_approx_of_same_point σ hRedMid))
    linarith [Real.sqrt_le_one.mpr hRedFirst, mul_le_mul_of_nonneg_right thresholdRight (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left hInvLogPowStep l₀.le]
  ·
    have hRange := (hG.rat.range.norm_le_of_boundedBy A.mass).1
    have hMean := norm_proj_sq_le B (s.two_le_budget _ _ _) (s.two_le_budget _ _ _) hy.rat.mean hG.rat.mean hy.hDistLeInvLamSq
      (controlled_approx_of_same_point 𝒮 j hj B G hG) hG.off (hz.controlled_approx_of_same_point.trans (by rw [hInvPow, hInvPow]; linarith [sq_nonneg x])) hpos
      (by rw [hMass, hInvPow]; exact hz.mean.trans (by rw [hInvPow]; linarith [sq_nonneg x]))
          (by rw [hInvPow]; linarith) le_rfl
    have hNormWLe : norm2 w ≤ norm2 (stabilizerProj B.X (ξ 0)) + 3 * s.invLambdaPow 16 := by
      linarith [norm_le_norm_add_dist w (stabilizerProj B.X (ξ 0)), dist_triangle w (stabilizerProj B.X (ξ 0).center2) (stabilizerProj B.X (ξ
          0)),
        (dist_stabilizerProj_le B.X (ξ 0).center2 (ξ 0)).trans_eq (dist_centered_eq_abs_first_moment (ξ 0))]
    have hProjNormLe : norm2 (stabilizerProj B.X (ξ 0)) ≤ s.lam ^ 4 := (norm_proj_le (stabilizer_fixed_closed_subcone B.X).1 (stabilizer_fixed_closed_subcone B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) thresholdRight 2)
      (show (3 * s.invLogPow (a' + 1)) ^ 2 ≤ s.invLogPow (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.invLogPow 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : norm2 y + upperScaleNN s.etaOfScale s.lam * norm2 G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul thresholdRight hRange (normOf_nonneg G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.invLambdaPow 2 * (norm2 y + upperScaleNN s.etaOfScale s.lam * norm2 G + 1) ≤ 1 := by
      rw [hInvPow]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.invLambdaPow 16 * norm2 (stabilizerProj B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left hProjNormLe (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← hInvPow]
          at this
      linarith [x₁ 12 (by norm_num)]
    have hMulOne := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have hInvLambdaSq : s.invLambdaPow 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [hInvPow]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (normOf_nonneg _) hNormWLe 2, mul_le_mul_of_nonneg_right hInvLogPowStep (sq_nonneg
        s.lam),
      show Ψ ≤ norm2 z₀ ^ 2 - norm2 (ξ 0) ^ 2 + 2 by rw [hΨ, hEmbed]; linarith [Q₁]]
  · refine (hz.red.conj2 (good.conj2 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, hRedMid, -⟩, hRedRest⟩ := hp
    obtain ⟨hSizeLow, -, -, prim⟩ := sizes r hRLambda
    have := prime_orbit_displacement_le p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, hLamMono (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (castSuccIndex (algClosureZMod p.1) ∘ σ) (hRedRest hRedMid)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.restrictValue p.1 z₀) (A.restrictValue p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.restrictValue p.1 z₀)]
    linarith
end AuxiliaryTheory.PrimeCoordinates
