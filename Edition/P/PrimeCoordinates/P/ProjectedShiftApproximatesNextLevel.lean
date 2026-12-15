/- Reading edition
Shows that projected shifts approximate the next tower level with an explicit error built
from δ, √(2Dν) and √(λ²/ρ), and bounds the distance from a shifted projection to its
projected value by ρ(3δ+1).
-/

module
public import P.PrimeCoordinates.P.ProjectedShiftConstruction
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.T.TowerParameterBoundsAtGoodPrimes
public import P.PrimeCoordinates.T.TwoSidedProjectedTowerEstimates

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p) {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (SampleDomain → ZMod q) → W.M.F} (hS : TaggedSlotIndex T j δ yo) {ρ : ℝ≥0}
include h hS
theorem _root_.ArithmeticCore.Scales.approx_next_level_of_projected_shift (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 E → Uniform2 E' → norm2 (ρ • T.q j E ⊞₂ s.lambdaNNReal • partitionValue W E') ≤ D)
    (hν : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (projectedShift s.lambdaNNReal ρ yo E)) ≤ ν) :
    ApproxLe (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lambdaNNReal • T.G (j + 1) E) (projectedShift s.lambdaNNReal ρ yo) :=
    fun E' E hu => by
  obtain ⟨hNondegEPrime, hRep11, algE⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨X, hNondegX, iX⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  have hPair := nondegenerate_pair_linear_forms hNondegX hRep11 (indep_of_determined_right iX (snd_factors_through_pair _ _))
  obtain ⟨B, hNondegB2, hBIndepPair⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (hNondegEPrime.1.pair2 hPair.1)
  have symmetric2 := T.q_equivariant j hj
  have hValAux := nondegenerate_neg_lift_shift hPair
  set shiftedX := shift2 X fun ω => -lift2 E ω with hShiftedDef
  have hShiftedDetermined : determinedBy shiftedX (pair2 X E) := by rw [hShiftedDef]; prove_determined_by
  have step : ∀ {B₁ A : SampleDomain → ZMod (p ^ n)}, Uniform2 (pair2 B₁ A) → Indep (pair2 B₁ A) (pair2 X E) →
      dist (stabilizerProj (pair2 A E) ((ρ • T.q j B₁ ⊞₂ s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) ⊞₂ upperUnit s.lambdaNNReal ρ yo X E))
        (s.lambdaNNReal • T.G (j + 1) A ⊞₂ projectedShift s.lambdaNNReal ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) ⊞₂ upperUnit s.lambdaNNReal ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo shiftedX) ⊞₂ s.lambdaNNReal • partitionValue W (pair2 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} hIndepBA quotientMap2 => by
    obtain ⟨hNondegB, hFixed8, i₁⟩ := nondegenerate_pair_iff.1 hIndepBA
    obtain ⟨uS, hShiftIndep⟩ := shift hFixed8 i₁.symm (factors_through_self B₁)
    have hScaledOutput := (symmetric2.outputNode _ hNondegB).smul ρ
    have hScaledPolar := (polar_partitionElement (W := W) uS.1).smul s.lambdaNNReal
    have hScaledQFixed : Invariant2 (pair2 B₁ A) (ρ • T.q j B₁) := fixed_smul_of_determined_by symmetric2.eqv hNondegB (fst_factors_through_pair _ _) ρ
    have fF2 : Invariant2 (pair2 B₁ A) (s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) := fixed_smul_of_determined_by partitionElement_equivariant uS (by prove_determined_by) _
    have hxPolar := (invariantPart_and_polar_box_of_indep hShiftIndep.symm hScaledOutput (fixed_smul_of_determined_by symmetric2.eqv hNondegB (factors_through_self _) ρ) (fixed_smul (partitionElement_fixedByStabilizer uS.1) s.lambdaNNReal)).2 hScaledPolar
    constructor
    · have e := projected_shift_eq_of_pair (eqv_smul symmetric2.eqv ρ) s.lambdaNNReal (nondegenerate_pair_linear_forms hFixed8 hNondegB i₁.symm)
      obtain ⟨n₄, hNodeSpec⟩ := T.scaled_q_bounds j hj ρ hρ A hFixed8
      have e' := projected_shift_eq_of_nondegenerate s.lambdaNNReal ρ hS.eqv hPair
      have := dist_proj_box_le_of_indep quotientMap2 (snd_factors_through_pair _ _) (snd_factors_through_pair _ _) (fixed_box hScaledQFixed fF2) (shift_sum_fixed_by_pair s.lambdaNNReal ρ hS.eqv hPair) hxPolar (e ▸ n₄)
        (hD _ _ hNondegB uS) (e' ▸ hν E hRep11)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((dist_box_le_right _ _ _).trans (Real.le_sqrt_of_sq_le hNodeSpec)))
    · rw [upperUnit, ← (indep_product_formulas quotientMap2 hScaledOutput hScaledPolar hxPolar hScaledQFixed fF2 (fixed_smul_of_determined_by hS.eqv hValAux hShiftedDetermined ρ)
        (fixed_smul_of_determined_by partitionElement_equivariant hNondegX (fst_factors_through_pair _ _) _)).2.2, (partitionElement_pair_of_indep (quotientMap2.mono (by prove_determined_by) (fst_factors_through_pair _ _))).1, smul_box,
        smul_box]
  have i₀ : Indep (pair2 B E') (pair2 X E) := (hBIndepPair.box_assoc2 (iX.box_assoc2 algE).2).1
  have u₀ := nondegenerate_pair_linear_forms hNondegB2 hNondegEPrime (indep_of_determined_right hBIndepPair (fst_factors_through_pair _ _))
  obtain ⟨u₁, i₁⟩ : Uniform2 (pair2 (fun ω => B ω + (project2 _ (lift2 X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pair2 (fun ω => B ω + (project2 _ (lift2 X) ω - E ω)) fun ω => E' ω + E ω) (pair2 X E) :=
    shift (f := fun ω => (project2 _ (lift2 X) ω - E ω, E ω)) u₀ i₀ (by prove_determined_by)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have hPairEq : partitionValue W (pair2 (fun ω => (E' ω + E ω) + (B ω + (project2 _ (lift2 X) ω - E ω))) X) =
      partitionValue W (pair2 (fun ω => E' ω + B ω) X) := by
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pair2, Prod.mk.injEq, project2, lift2] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : determinedBy (pair2 E' E) (pair2 (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hBIndepShifted : Indep B shiftedX := indep_of_determined_right hBIndepPair (determined_by_trans hShiftedDetermined (snd_factors_through_pair _ _))
  have down2 := hS.down2 shiftedX hValAux B hNondegB2 hBIndepShifted
  have wrap := (shift_wraparound_prob_le hNondegX (V := fun ω => -lift2 E ω) (indep_of_determined_right iX (by prove_determined_by)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using abs_integerLift_le_modulus E ω).trans hPowLe23
  have dq := controlled_approx_of_same_point h.two_le_J h.log_card_prime_power_le_J symmetric2.eqv (app_le_app_iff.1 (T.q_le_integrated_column_dimension j hj)) (nondegenerate_pair_iff.1 u₁).1
    (shift (f := fun ω => ((shiftedX ω).val : ZMod (p ^ n))) hNondegB2 hBIndepShifted (by prove_determined_by)).1
    ((prob_mono fun ω hNonzero hw => hNonzero (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, integer_lift_cast_eq] at this
      rw [project2, sub_eq_add_neg, ← this, lift2, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.exists_rounded_average 3, h.exists_rounded_average 4])))
  have maskedPushforward : dist (ρ • (T.q j (fun ω => B ω + (project2 _ (lift2 X) ω - E ω)) ⊞₂ yo shiftedX) ⊞₂
      s.lambdaNNReal • partitionValue W (pair2 (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo shiftedX) ⊞₂ s.lambdaNNReal • partitionValue W (pair2 (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (dist_box_le_right _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((dist_box_le_right _ _ _).trans dq) down2).trans ?_)) ρ.coe_nonneg
    linarith [h.four_mul_scale_bound_le_one h.upper_scale_bounds.2]
  rw [b₀] at a₀
  rw [b₁, hPairEq, stabilizer_proj_eq_of_mutual_dep (Z' := pair2 E' E) (by prove_determined_by) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((dist_proj_le2 _ _ _).trans maskedPushforward)) a₀).trans_eq (by ring))
theorem _root_.ArithmeticCore.Scales.dist_proj_to_projected_shift_le (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : TowerShiftBounds T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} {E : SampleDomain → ZMod (p ^ n)}
    (hNondegX : Uniform2 X) (hRep11 : Uniform2 E) (hi : Indep X (pair2 E X')) (hat : prob (fun ω => E ω ≠ project2 _ (lift2 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))) (projectedShift s.lambdaNNReal ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValAux, hShiftNondeg⟩ := nondegenerate_indep_integer_shift (V := lift2 X') hNondegX hi (by prove_determined_by)
  have hLinearFormsNondeg := nondegenerate_pair_linear_forms hValAux hRep11 (indep_of_determined_right hShiftNondeg (fst_factors_through_pair _ _))
  have hXDetermined : determinedBy X (pair2 (shift2 X (lift2 X')) X') := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, shift2, lift2] at e
    simpa [e.2] using e.1
  rw [projected_shift_eq_of_nondegenerate s.lambdaNNReal ρ hS.eqv hLinearFormsNondeg, ← stabilizer_proj_eq_of_indep hShiftNondeg (fst_factors_through_pair _ _) (shift_sum_fixed_by_pair s.lambdaNNReal ρ hS.eqv hLinearFormsNondeg),
    ← stabilizer_proj_eq_of_indep hShiftNondeg (snd_factors_through_pair _ _) (fixed_box (fixed_smul_of_determined_by hS.eqv hNondegX hXDetermined ρ) (fixed_smul_of_determined_by partitionElement_equivariant hValAux (fst_factors_through_pair _ _) _))]
  refine (dist_proj_le2 _ _ _).trans ((dist_box_le_right _ _ _).trans ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : SampleDomain → ℤ := fun ω => if E ω = project2 _ (lift2 X') ω then lift2 X' ω - lift2 E ω else 0 with hV
  have hVDetermined : determinedBy V (pair2 E X') := by rw [hV]; prove_determined_by
  have one := hP.one X V hNondegX (indep_of_determined_right hi hVDetermined) fun ω => by
    have h₁ : (lift2 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus E ω
    have h₂ := integer_lift_le_modulus X' ω
    have h₃ := integer_lift_nonneg E ω
    have h₄ := integer_lift_nonneg X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, integer_lift_cast_eq, e, project2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := controlled_approx_of_same_point h.two_le_J hq hS.eqv hS.up (nondegenerate_indep_integer_shift hNondegX hi hVDetermined).1 (nondegenerate_neg_lift_shift hLinearFormsNondeg)
    ((prob_mono fun ω hNonzero e => hNonzero (by simp only [shift2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (shift2 (shift2 X (lift2 X')) fun ω => -lift2 E ω)) (yo (shift2 X V)),
    h.four_mul_scale_bound_le_one h.upper_scale_bounds.2]
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
