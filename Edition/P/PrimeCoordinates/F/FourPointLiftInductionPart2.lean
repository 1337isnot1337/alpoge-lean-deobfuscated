/- Reading edition
Combines uniform coordinate approximation with bounded input lifts to establish four-point
hypotheses and uses them to obtain bounded input lifts at the next level.
-/

module
public import P.PrimeCoordinates.I.InitialLiftsAndSumProductStatesPart2
public import P.PrimeCoordinates.T.TowerShiftBoundsAlongScalesPart2
import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem residue_zero_iff_exists_nsmul {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ExplicitAbc d n C₀ j a c → HasUniformCoordinateApproximation d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := exists_scales_for_nondegenerate_pair n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, hInfLeRight⟩ := exists_rat_stabilizerProj_approx (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_scale_bounds, h, hInfLeRight, wittAdditionPullback (n := n) hA h₀ 4, hloc, eventually_next_budget_bound n h₀, eventually_small_budget n h₀,
    eventually_one_le_invLogPow_mul_lambda (b + a' + 3), eventually_one_le_invLogPow_mul_lambda (b + 1), eventually_invLambda_le_invLogPow 3 (a' + 1), eventually_mul_lambda_pow_le_J 1 C₁]
    with s hs h hInfLeRight hcop hloc hper small one one' invLambdaPow hIndexJ 𝒮
  set q := s.budget n C₀ (ex n j + 1)
  set q' := s.budget n C₀ (ex n (j + 1) + 1)
  set e := s.invLogPow (b + a' + 3)
  have hl := hs.eventually_lam_pos
  obtain ⟨l, y, hy, primeDensityFilter⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := mostPrimes_choice primeDensityFilter
  obtain ⟨l', hl'⟩ := exists_digitIndex_ne_pair q' (digitIndex q l)
  obtain ⟨B, hBX, hBSpec⟩ := exists_box_of_distinct_indices (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _) hl'
  have hu : Uniform2 (pair2 (coord2 q l) (coord2 q' l')) :=
    hBX ▸ hBSpec ▸ B.exists_uniform_multiplier_of_lifts (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _)
  obtain ⟨hX, hX', hi⟩ := nondegenerate_pair_iff.1 hu
  have hW : Uniform2 (shift2 (coord2 q l) (lift2 (coord2 q' l'))) :=
    nondegenerate_shift_of_indep hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [lift2, e])
  obtain ⟨w, hw, controlled_approx_of_same_point⟩ := hInfLeRight 𝒮 (coord2 q' l') (shift2 (coord2 q l) (lift2 (coord2 q' l'))) y
    (fun p => yo p (coord2 q l)) hX'.1 hW (small _ (ex_add_one_le n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => stabilizerProj (coord2 q' l') (s.rho2 r • yo p (coord2 q l) ⊞₂
    s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 (coord2 q l) (lift2 (coord2 q' l')))))
    hw le_rfl (by linarith [hs.J_le_twice_sq])
  refine ⟨l', w, hw, ((hyo.conj2 controlled_approx_of_same_point).conj2 hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.errorBound_antitone (show a' + 1 ≤ b + a' + 3 + r by omega), hs.hundred_mul_errorBound_succ_le a', hs.errorBound_pos (a' + 1),
      hs.exceptionRate_antitone (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨hFormula, hGen, hyBound⟩, hDerivation⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo p (coord2 q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left hyBound (pow_nonneg hs.t_pos.le r)).trans_eq ?_
    rw [← mul_assoc, hs.t_pow_mul_errorBound_add]
  have hErrorMulLe := mul_le_mul_of_nonneg_right (hs.errorBound_antitone (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.errorBound_antitone (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have hMulLe := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show b < b + a' + 3 by omega)) hl.le
  have hMulLeStep := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < b + a' + 3 by omega)) hl.le
  have hScaledErrorA := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hl.le
  have hStep := hs.exceptionRate_le_one 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (coord2 q l) (coord2 q' l')
    (hFormula.mono hErrorMulLe)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ hFormula hGen).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj (coord2 q' l') (s.rho2 r • yo p (coord2 q l) ⊞₂
    s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 (coord2 q l) (lift2 (coord2 q' l')))))) ((𝒮 p).shiftIncrement (yh E))
  rw [(𝒮 p).dist_pushforward] at this
  linarith [hd E hE]

theorem exists_transfer_parameters {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasUniformCoordinateApproximation d n C₀ j a c → HasBoundedInputLifts d n C₀ j a c → FourPointHypotheses d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := exists_box_witness_step n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, hCOneSpec⟩ := exists_rat_approx_add_reduction hA h₀ 5
  obtain ⟨C₂, hGenerated⟩ := exists_rat_near_stabilizerProj (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 hEvent => ?_⟩
  filter_upwards [eventually_scale_bounds, h3, hEvent, hCOneSpec, hGenerated, h4, eventually_small_budget n h₀,
    eventually_coord_primePowerApprox n h₀, eventually_sizeParams_integerLift n h₀,
    eventually_one_le_scale_bound n (C₀ := C₀) (by omega), eventually_one_le_invLogPow_mul_lambda (b + a' + 3), eventually_invLambda_le_invLogPow 2 (a' + 1), eventually_mul_lambda_pow_le_J 1 (c + 1)]
    with s hs h3 hEvent hCOneSpec hGenerated h4 small hat hConstantCase2 hb one invLambdaPow hIndexJ 𝒮
  set q' := s.budget n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.eventually_lam_pos
  obtain ⟨l, y, hy, primeDensityFilter⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := exists_digitIndex_ne_pair (s.budget n C₀ 1) (digitIndex q' l)
  obtain ⟨B, rfl, rfl⟩ := exists_box_of_distinct_indices (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ 1) hl₂
  obtain ⟨G, hG, hGSpec⟩ := hEvent 𝒮 (lift2 B.Y) (hConstantCase2 1 B.secondIndex le_rfl) fun ω =>
    (abs_integerLift_le_modulus B.Y ω).trans (by exact_mod_cast budget_mono2 hb (one_le_ex n j))
  have hSmul := hG.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal] at hSmul
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.hundred_mul_t_le_sq hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.hundred_le_lam hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.twice_pow_le c.le_succ
  obtain ⟨hzMem, hzt, -, hRest⟩ := hCOneSpec y (s.lambdaNNReal • G) _ _ _ _ hy hSmul (hs.twice_pow_le (by norm_num))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ 5 by norm_num)]) (by linarith [hs.J_le_cube])
    (by rw [← pow_succ']; linarith [hs.J_le_cube])
  have hQ : ForMostGoodPrimes (s.invLogPow a) fun p => ∃ z : {z : (𝒮 p).W.M.F // Invariant2 (pair2 B.X B.Y) z},
      (∃ yh : (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, PrimePowerApproximation s E (lift2 B.X) → dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yh E)) ≤ s.invLogPow a * s.lam) ∧
        ∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.lambdaNNReal • (𝒮 p).T.G j E₂) ≤ 4 * (s.invLogPow a * s.lam) + 1) ∧
      (s.invLogPow a * s.lam ≤ s.invLogPow b * s.lam → norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z.1)) ≤ s.invLogPow b * s.lam →
        norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z.1))) ≤ s.invLogPow b * s.lam →
        ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) → dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.invLogPow (a' + 1) * s.lam) :=
    primeDensityFilter.mono le_rfl fun p ⟨yh, mid, controlled_approx_of_same_point⟩ => by
      obtain ⟨z, hz, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, hz⟩, ⟨yh, controlled_approx_of_same_point, nz⟩, fin⟩
  have : ∀ p : PowerOfTwoConstraints C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // Invariant2 (pair2 B.X B.Y) z} :=
    fun _ => ⟨⟨0, fixedByStabilizer_zero _⟩⟩
  obtain ⟨hQPoint, hQRest⟩ := mostPrimes_choice hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.hundred_mul_lam_pow_le_of_lt (show c < c + C₁ + 2 by omega),
      hs.hundred_mul_lam_pow_le_of_lt (show c + 1 < c + C₁ + 2 by omega),
      hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 2 by omega), hs.one_le_lam_pow (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.hundred_mul_lam_pow_le_of_lt (show 4 < 5 by omega), hs.twice_pow_le (show 2 ≤ 4 by omega), hs.one_le_lam_pow 4,
      hs.hundred_mul_lam_mul_t_sq_le_lam_sq, h₁, h₂]
  obtain ⟨w, hw, -, -, hwLast⟩ := hGenerated 𝒮 B hzMem _ (fun p => (hQPoint p).1)
    (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ 1)
    (small _ (ex_add_one_le n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (hQPoint p).2
  refine ⟨B.firstIndex, w, hw, (((hQRest.conj2 hGSpec).conj2 hRest).conj2 hwLast).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a by omega), hs.hundred_mul_errorBound_succ_le a',
      hs.errorBound_pos a, hs.exceptionRate_antitone (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, hMid, nz⟩, fin⟩, hNear⟩, hFAux⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, hEOne⟩ := hat (ex n (j + 1) + 1) B.firstIndex (by omega) p
  obtain ⟨E₂, hETwo⟩ := hat 1 B.secondIndex le_rfl p
  rw [ArithmeticModel.reduce_smul] at hFAux
  have d₁ := dist_box_eq_of_compatible (A.restrictValue p.1 y) (s.lambdaNNReal • A.restrictValue p.1 G) ((𝒮 p).shiftIncrement (yh E₁))
    (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E₂))
  rw [MetricCone.dist_smul_smul, hs.lambdaNNReal] at d₁
  have d₂ := nz E₁ E₂ hEOne hETwo
  rw [← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.restrictValue p.1 hzMem) (A.restrictValue p.1 y ⊞₂ s.lambdaNNReal • A.restrictValue p.1 G)
    ((𝒮 p).shiftIncrement (yh E₁) ⊞₂ s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E₂)) ((𝒮 p).shiftIncrement (hQPoint p).1)
  have hD := mul_le_mul_of_nonneg_left (hNear E₂ hETwo) hl.le
  have hErrorMulLe := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.restrictValue p.1 hzMem) ((𝒮 p).shiftIncrement (hQPoint p).1) + 20 ≤ 44 * (s.invLogPow a * s.lam) := by
    linarith [hMid E₁ hEOne, hs.exceptionRate_le_one 5]
  have hFin := fin (mul_le_mul_of_nonneg_right (hs.errorBound_antitone (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.rename2 (loc_integerLift (nondegenerate_coord2 (s.two_le_budget n C₀ _) B.firstIndex).1) (B.g 6))
  rw [← ((𝒮 p).T.q_equivariant j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_group_smul] at hFin
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.restrictValue p.1 w)
    ((𝒮 p).shiftIncrement (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (hQPoint p).1)))
    (B.g 6 • (𝒮 p).shiftIncrement ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hl.le]

theorem is_unit_of_componentwise_is_unit {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, FourPointHypotheses d n C₀ j a c → HasBoundedInputLifts d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := exists_projection_approx_next_level n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, hInfLeRight⟩ := exists_rat_stabilizerProj_approx (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_scale_bounds, h, hInfLeRight, hloc, eventually_approx_bounded_radius (n := n) hA h₀ 1, eventually_tower_norm_le_one n, eventually_small_budget n h₀,
    eventually_invLambda_le_invLogPow 6 (a' + 1)] with s hs h hInfLeRight hloc hDistBound2 hG small invLambdaPow 𝒮 V hConstantCase2 hV
  set q' := s.budget n C₀ (ex n (j + 1) + 1)
  have hl := hs.eventually_lam_pos
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := hConstantCase2.1
  obtain ⟨g, l', hl', hg⟩ := exists_rename_coord_outside q' l I
  have hX := nondegenerate_coord2 (s.two_le_budget n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (coord2 q' l') V :=
    indep_of_disjoint_supports (coord_dependsOn_singleton q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.q_equivariant j hj).eqv)
    (loc_integerLift (nondegenerate_coord2 (s.two_le_budget n C₀ _) l).1) g
  have hV' : rename2 g (lift2 (coord2 q' l)) = lift2 (coord2 q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ hApproximation7 hd using fun p : PowerOfTwoConstraints C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (coord2 q' l') V hX hi hConstantCase2 hV
  obtain ⟨w, hw, controlled_approx_of_same_point⟩ := hInfLeRight 𝒮 V (shift2 (coord2 q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) hConstantCase2.1
    (nondegenerate_shift_of_indep hX hi) (small _ (ex_add_one_le n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have hKMulLambda : k * s.lambdaNNReal = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.lambdaNNReal, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : GoodApprox 𝒮 (s.invLogPow (a' + 2 + r) + 2 * s.invLambdaPow 1)
      (s.invLogPow (a' + 2) + 3 * s.invLambdaPow 1 + s.invLogPow (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.conj2 controlled_approx_of_same_point).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).shiftIncrement ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).shiftIncrement (s.lambdaNNReal • (𝒮 p).T.G (j + 1) E) := by
      rw [ImportedHeightTransferSite.pushforward_smul, smul_smul, hKMulLambda, one_smul]
    rw [ArithmeticModel.reduce_smul, e₁, MetricCone.dist_smul_smul, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.restrictValue p.1 (g • y)) ((𝒮 p).shiftIncrement ((𝒮 p).T.q j (E₀ p))) ≤
        s.invLogPow (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (hApproximation7 p)) (pow_nonneg hs.t_pos.le r)).trans_eq ?_
      rw [← mul_assoc, hs.t_pow_mul_errorBound_add]
    have h₃ := hd p E hE
    rw [← (𝒮 p).dist_pushforward] at h₃
    linarith [dist_triangle (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj V (s.rho2 r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 (coord2 q' l') V))))
      ((𝒮 p).shiftIncrement (s.lambdaNNReal • (𝒮 p).T.G (j + 1) E)), hs.lam_mul_exceptionRate_one]
  have e₂ := hs.errorBound_antitone (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.errorBound_antitone (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.hundred_mul_errorBound_le_one (show 0 < a' + 1 by omega)
  have e₅ := hs.hundred_mul_errorBound_succ_le a'
  have t₁ := hs.exceptionRate_pos 1
  obtain ⟨y', hy', hl'⟩ := hDistBound2 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.G_norm_sq_and_gaussian_moments (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.up_symmetric (j + 1) hj').outputNode E hE).mean2⟩) hConstantCase2 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.one_le_height)

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
