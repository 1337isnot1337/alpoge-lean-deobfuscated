/- Reading edition
Bounds the distance between partition elements under a first-digit tail decomposition, and
constructs residue approximations whose shifted tower projections stay within √(λ²/ρ)+3 or
8 times the entropy bound of the target level.
-/

module
public import P.PrimeCoordinates.S.ScaleParameterSetConstraintsPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.T.TowerParameterBoundsAtGoodPrimesPart2
public import P.PrimeCoordinates.R.ResidueSplittingProjectionEstimatesPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
include h
omit [NeZero p] [W.IsDense] in
theorem _root_.ArithmeticCore.Scales.dist_partition_pair_le_of_lift_error {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : SampleDomain → ZMod q} {E : SampleDomain → ZMod m}
    {Q : SampleDomain → Fin (q / m)} (hX : Loc X) (hu : Loc (pair2 E Q))
    (hpr : prob (fun ω => lift2 X ω ≠ lift2 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (partitionValue W X) (partitionValue W (pair2 E Q)) ≤ 2 * ackermannBound2 s := by
  have back : determinedBy (pair2 E Q) fun ω => lift2 E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have hEEq : E ω = E ω' := by simpa [integer_lift_cast_eq] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lift2, hEEq, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext hEEq (Fin.ext e)
  have hFactorsPair : determinedBy (fun ω => lift2 E ω + m * (Q ω : ℕ)) (pair2 E Q) := by prove_determined_by
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : SampleDomain → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [partitionElement_eq_of_refines (determined_by_integer_lift X) (by prove_determined_by : determinedBy (lift2 X) X), partitionElement_eq_of_refines back hFactorsPair]
  refine dist_partition_le_of_disagreement h.two_le_J (hX.of_determined (by prove_determined_by)) (hu.of_determined hFactorsPair) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pair2 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
theorem _root_.ArithmeticCore.Scales.exists_shift_approx_tower_step_bound {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hRhoLeLam : ρ ≤ s.lam)
    {X' : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hRatioLe9 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : SampleDomain → ZMod (p ^ n)} (hNondegXZero : Uniform2 X₀)
    (hXZeroIndep : prob (fun ω => X₀ ω ≠ project2 _ (lift2 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hNondegL : Uniform2 L₀)
    (hLZeroIndep : prob (fun ω => L₀ ω ≠ project2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, PrimePowerApproximation s E₀ (lift2 X') ∧ ∀ E, PrimePowerApproximation s E V →
      dist (stabilizerProj V (ρ • T.q j E₀ ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X' V))) (s.lambdaNNReal • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨roundedFourth, hRoundFourth⟩ := h.exists_rounded_average 4
  obtain ⟨hRound, conclusion_of_auxiliary_hypotheses⟩ := h.exists_rounded_average 3
  obtain ⟨L, hNondegenerate9, iL, hLBound7⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) V) hi.symm (by prove_determined_by) hNondegL
  obtain ⟨E₀, hEZeroNondeg, hEZeroIndep2, hEZeroErr⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) (lift2 X')) iL.symm (by prove_determined_by) hNondegXZero
  replace hLBound7 := hLBound7.trans hLZeroIndep
  replace hEZeroErr := hEZeroErr.trans hXZeroIndep
  refine ⟨E₀, ⟨hEZeroNondeg, hEZeroErr.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hFstCond, hSndCond⟩ := nondegenerate_indep_integer_shift hX iL.symm (snd_factors_through_pair _ _)
  obtain ⟨E'', Q, hPairNondeg, hQProp, split⟩ := exists_splitting_of_ker_le_range hle hFstCond hSndCond
  replace split := split.trans (by exact_mod_cast hPowLe23)
  have wrap := (shift_wraparound_prob_le hX hi hm).trans hRatioLe9
  have hENondeg := (nondegenerate_pair_iff.1 hPairNondeg).1
  have uD := (nondegenerate_indep_sub hENondeg (hQProp.mono (fst_factors_through_pair _ _) (fst_factors_through_pair _ _)) (factors_through_self L)).1
  have hDiffProbLe : prob (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (event_measure_le_add_of_imp_or (prob_or_le_add hEZeroErr hLBound7) (prob_or_le_add split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, project2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, integer_lift_cast_eq] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have hLevel := T.q_equivariant j hj
  have dq := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J hLevel.eqv (app_le_app_iff.1 (T.q_le_integrated_column_dimension j hj)) hEZeroNondeg uD hDiffProbLe
  have hScaleRegime := ArithmeticCore.Scales.dist_partition_pair_le_of_lift_error (W := W) h hq hFstCond.1 hPairNondeg.1 (split.trans (by linarith))
  have hApproxNext := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J (T.up_symmetric (j + 1) hj).eqv (approx_le_zero_of_le_partition (T.generator_mono (j + 1) hj)) hNondegenerate9 hE.1
    ((event_measure_le_add_of_imp_or hLBound7 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.lambdaNNReal • partitionValue W (pair2 E'' Q) with hu'
  have e₁ : stabilizerProj (pair2 L V) u = stabilizerProj V u := stabilizer_proj_eq_of_indep hEZeroIndep2 (snd_factors_through_pair _ _)
    (fixed_box (fixed_smul_of_determined_by hLevel.eqv hEZeroNondeg (by prove_determined_by) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hFstCond (by prove_determined_by) _))
  have e₂ : stabilizerProj (pair2 L V) u' = stabilizerProj L u' := stabilizer_proj_eq_of_indep hQProp (fst_factors_through_pair _ _)
    (fixed_box (fixed_smul_of_determined_by hLevel.eqv uD (by prove_determined_by) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hPairNondeg (fst_factors_through_pair _ _) _))
  have e₃ : stabilizerProj L u' = meet2 W s.lambdaNNReal (fun E' => ρ • T.q j E') L :=
    stabilizer_proj_sub_box_add_partition (eqv_smul hLevel.eqv ρ) s.lambdaNNReal hPairNondeg hNondegenerate9 (indep_of_determined_right hQProp (fst_factors_through_pair _ _))
  have hLeSqrt := Real.le_sqrt_of_sq_le (T.scaled_q_bounds j hj ρ hρ L hNondegenerate9).2
  have hDistLeTwo : dist u u' ≤ 2 := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, h.coe_level_param]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * ackermannBound2 s) := by
      refine mul_le_mul hRhoLeLam (dq.trans ?_) dist_nonneg h.eventually_lam_pos.le
      have := h.upper_scale_bounds.2
      have := ackermann_bound_nonneg s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left hScaleRegime h.eventually_lam_pos.le
    nlinarith [h.hLamAck, h.four_mul_scale_bound_le_one (ϱ := s.lam) (by linarith [h.eventually_lam_pos]), ackermann_bound_nonneg s, h.eventually_lam_pos]
  have hDistSmulLeOne : dist (s.lambdaNNReal • T.G (j + 1) L) (s.lambdaNNReal • T.G (j + 1) E) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, h.coe_level_param]
    refine (mul_le_mul_of_nonneg_left hApproxNext h.eventually_lam_pos.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.four_mul_scale_bound_le_one (ϱ := s.lam) (by linarith [h.eventually_lam_pos])
  have hPairBound := (dist_proj_le2 (pair2 L V) u u').trans hDistLeTwo
  rw [e₁, e₂, e₃] at hPairBound
  linarith [dist_triangle4 (stabilizerProj V u) (meet2 W s.lambdaNNReal (fun E' => ρ • T.q j E') L) (s.lambdaNNReal • T.G (j + 1) L)
    (s.lambdaNNReal • T.G (j + 1) E), show dist (meet2 W s.lambdaNNReal (fun E' => ρ • T.q j E') L) (s.lambdaNNReal • T.G (j + 1) L) ≤ _ from hLeSqrt]
theorem _root_.ArithmeticCore.Scales.exists_affine_residue_proj_coupling {x x' : (SampleDomain → ZMod (p ^ n)) → W.M.F} {X Y : SampleDomain → ℤ} {Q : ℤ} {E' L₀ : SampleDomain → ZMod (p ^ n)} (hx : EquivariantPolarFamily x)
    (hx' : EquivariantPolarFamily x') (le : Le x (partitionValue W)) (hNondegL : Uniform2 L₀)
    (hLZeroIndep : prob (fun ω => L₀ ω ≠ project2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (hEPrimeNondegenerate : Uniform2 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hFourMulAddLe : prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * ackermannBound2 s := by
  obtain ⟨roundedFourth, hRoundFourth⟩ := h.exists_rounded_average 4
  obtain ⟨hRound, conclusion_of_auxiliary_hypotheses⟩ := h.exists_rounded_average 3
  set V := fun ω => X ω + Q * Y ω with hV
  have hCastFactors : determinedBy (project2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, hNondegenerate9, iL, hLBound7⟩ := exists_indep_coupling_le_error hi.symm hCastFactors hNondegL
  replace hLBound7 := hLBound7.trans hLZeroIndep
  obtain ⟨u₁, i₁⟩ := nondegenerate_indep_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) hNondegenerate9 (indep_of_determined_left iL (fst_factors_through_pair _ _))
    (by prove_determined_by)
  refine ⟨_, E', nondegenerate_pair_linear_forms u₁ hEPrimeNondegenerate i₁, ?_, fun E hE => ?_⟩
  · refine (event_measure_le_add_of_imp_or hLBound7 hFourMulAddLe fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, project2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show linearCombo (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [linearCombo], box_comm,
    proj_box_eq_of_indep iL.symm (snd_factors_through_pair _ _) (hx'.outputNode _ hEPrimeNondegenerate) (hx'.eqv.perm_apply_eq_of_fixes_torsion hEPrimeNondegenerate) ((hx.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9).mono (fst_factors_through_pair _ _))]
  have d₁ := dist_stabilizer_proj_of_approx h.two_le_J h.log_card_prime_power_le_J hx.eqv (approx_le_zero_of_le_partition le) hNondegenerate9 hi.2.1 hCastFactors hLBound7 (by linarith)
  have d₂ := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J hx.eqv (approx_le_zero_of_le_partition le) hNondegenerate9 hE.1
    ((event_measure_le_add_of_imp_or hLBound7 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabilizerProj V (x L)) (x E) (x L)]
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
