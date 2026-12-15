/- Reading edition
Combines approximate partition domination, line shift control, and fixed projection bounds
to obtain upper and lower tower comparisons and an explicit projected shift error.
-/

module

public import P.PrimeCoordinates.P.ProjectedShiftConstruction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstants2 W n lam η} {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : ApproxLe δ₁ yh fun E => lam.toNNReal • partitionValue W E)
    (remaining_condition : ∀ E E', Uniform2 (pair2 E E') → dist (c • T.G j E' ⊞₂ yh (linearCombo E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 E → Uniform2 E' → norm2 (lam.toNNReal • partitionValue W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, Uniform2 E → norm2 (fixedProj (yh E)) ≤ ν) :
    ApproxLe (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨hRep11, hIndepU, hRep12⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨basePoint, hMeasA, hIndep7⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) hu.1
  obtain ⟨E', hEPrimeNondegenerate, hIndepE⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (hu.1.pair2 hMeasA.1)
  have i₀ : Indep E₀ basePoint := (indep_of_determined_right hIndep7 (snd_factors_through_pair _ _)).symm
  have fL : ∀ A B : SampleDomain → ZMod (p ^ n), determinedBy (linearCombo A B p) (pair2 A B) := fun A B => by unfold linearCombo; prove_determined_by
  obtain ⟨hNondeg, hCompat5⟩ : Uniform2 (linearCombo E₀ basePoint p) ∧ Indep (linearCombo E₀ basePoint p) basePoint := shift hIndepU i₀ (by prove_determined_by)
  set l := lam.toNNReal
  have symmetric2 := T.up_symmetric j hj.le
  have hSmulMem : ∀ {L}, Uniform2 L → InFixedPolar (c • T.G j L) := fun hL => (symmetric2.outputNode _ hL).smul c
  have hSmulRel : ∀ {L}, Uniform2 L → Invariant2 L (c • T.G j L) := fun hL => fixed_smul_of_determined_by symmetric2.eqv hL (factors_through_self _) c
  have hSmulFixed5 : Invariant2 (linearCombo E₀ basePoint p) (l • partitionValue W (linearCombo E₀ basePoint p)) := fixed_smul (partitionElement_fixedByStabilizer hNondeg.1) l
  set x := l • partitionValue W (linearCombo E₀ basePoint p) ⊞₂ c • T.G j basePoint with hx
  have fx : Invariant2 (pair2 E₀ basePoint) x := fixed_box (hSmulFixed5.mono (fL _ _)) ((hSmulRel hMeasA).mono (snd_factors_through_pair _ _))
  have hxPolar : InFixedPolar x := (invariantPart_and_polar_box_of_indep hCompat5 ((polar_partitionElement hNondeg.1).smul l) hSmulFixed5 (hSmulRel hMeasA)).2 (hSmulMem hMeasA)
  have hFEq : stabilizerProj E₀ x = l • T.f j E₀ := T.stabilizerProj_eq_smul_f j hj c hc E₀ basePoint (nondegenerate_pair_linear_forms hIndepU hMeasA i₀)
  have step : ∀ {A A' : SampleDomain → ZMod (p ^ n)}, Uniform2 A → Uniform2 A' → Indep A (pair2 E₀ basePoint) →
      Indep A' (pair2 (pair2 A E₀) basePoint) →
      dist (stabilizerProj (pair2 E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (linearCombo A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j basePoint) ⊞₂ (yh (linearCombo A A' p) ⊞₂ l • partitionValue W (linearCombo E₀ basePoint p)) ∧
      Uniform2 (pair2 (linearCombo A A' p) (linearCombo E₀ basePoint p)) := fun {A A'} hIndepLeft hShiftNondegenerate iA hShiftIndep7 => by
    have hRel : Invariant2 (pair2 (pair2 A E₀) basePoint) (yh A) := (hy.perm_apply_eq_of_fixes_torsion hIndepLeft).mono (by prove_determined_by)
    have fx' : Invariant2 (pair2 (pair2 A E₀) basePoint) x := fx.mono (by prove_determined_by)
    obtain ⟨hNondegenerate9, iL⟩ : Uniform2 (pair2 (linearCombo A A' p) (linearCombo E₀ basePoint p)) ∧ Indep (pair2 (linearCombo A A' p) (linearCombo E₀ basePoint p)) (pair2 A' basePoint) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * basePoint ω))
        (nondegenerate_pair_linear_forms hIndepLeft hIndepU (indep_of_determined_right iA (fst_factors_through_pair _ _))) (hShiftIndep7.box_assoc2 (iA.box_assoc2 i₀).1).2 (by prove_determined_by)
    refine ⟨?_, ?_, hNondegenerate9⟩
    · rw [← (dist_box_and_assoc_of_indep hShiftIndep7 (hSmulMem hShiftNondegenerate) (hSmulRel hShiftNondegenerate) hRel fx').2,
        proj_box_eq_of_indep hShiftIndep7 (by prove_determined_by) (hSmulMem hShiftNondegenerate) (hSmulRel hShiftNondegenerate) (fixed_box hRel fx'), box_comm (yh A), box_comm (yh A), ← hFEq]
      have := dist_proj_box_le_of_indep iA.symm (fst_factors_through_pair _ _) (factors_through_self A) fx (hy.perm_apply_eq_of_fixes_torsion hIndepLeft) hxPolar
        (hFEq ▸ ((T.prepend_digit_symmetric j hj).outputNode _ hIndepU).smul l) (hD _ _ hNondeg hMeasA) ((stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hIndepLeft)).symm ▸ hν A hIndepLeft)
      rwa [stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hIndepLeft)] at this
    · rw [hx, box_comm (l • partitionValue W _)]
      exact (indep_product_formulas iL.symm (hSmulMem hShiftNondegenerate) (hSmulMem hMeasA)
        ((invariantPart_and_polar_box_of_indep (indep_of_determined_right hShiftIndep7 (snd_factors_through_pair _ _)) (hSmulMem hShiftNondegenerate) (hSmulRel hShiftNondegenerate) (hSmulRel hMeasA)).2 (hSmulMem hMeasA))
        ((hSmulRel hShiftNondegenerate).mono (fst_factors_through_pair _ _)) ((hSmulRel hMeasA).mono (snd_factors_through_pair _ _))
        ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hNondegenerate9).1).mono (fst_factors_through_pair _ _)) (hSmulFixed5.mono (snd_factors_through_pair _ _))).2.2
  have hIndep : Indep E (pair2 E₀ basePoint) := ((indep_of_determined_right hIndep7 (by prove_determined_by : determinedBy (pair2 E₀ E) (pair2 E E₀))).box_assoc2
    hRep12.symm).1.symm.mono (factors_through_self _) (by prove_determined_by)
  obtain ⟨hIndepLeft, iA⟩ := shift hRep11 hIndep (fst_factors_through_pair _ _)
  obtain ⟨hShiftNondegenerate, hShiftIndep7⟩ := shift hEPrimeNondegenerate hIndepE (snd_factors_through_pair _ _)
  obtain ⟨a₀, b₀, hNondegenerate9⟩ := step hRep11 hEPrimeNondegenerate hIndep hIndepE
  obtain ⟨a₁, b₁, -⟩ := step hIndepLeft hShiftNondegenerate iA (indep_of_determined_right hShiftIndep7 (by prove_determined_by))
  have hTrans := (dist_box_le_right _ _ x).trans (remaining_condition E E' (nondegenerate_pair_linear_forms hRep11 hEPrimeNondegenerate (indep_of_determined_right hIndepE (by prove_determined_by)).symm))
  have hTrans2 := (dist_box_le_right _ _ x).trans (remaining_condition _ _ (nondegenerate_pair_linear_forms hIndepLeft hShiftNondegenerate (indep_of_determined_right hShiftIndep7 (by prove_determined_by)).symm))
  have flat := T.G_le_self j hj.le _ _ (nondegenerate_pair_linear_forms hEPrimeNondegenerate hMeasA (indep_of_determined_right hIndepE (snd_factors_through_pair _ _)))
  rw [b₀] at hTrans
  rw [b₁, ← smul_box, flat, smul_box, show linearCombo (fun ω => E ω + E₀ ω) (fun ω => E' ω + basePoint ω) p =
    fun ω => linearCombo E E' p ω + linearCombo E₀ basePoint p ω from funext fun ω => by simp only [linearCombo]; ring] at hTrans2
  have mid := (dist_box_le_left (c • T.G j E' ⊞₂ c • T.G j basePoint) _ _).trans (up _ _ hNondegenerate9)
  have normalizedSpecialization := (dist_proj_le2 (pair2 E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le hTrans2) mid) hTrans))
  have part : determinedBy (pair2 E₀ E) (pair2 E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [stabilizer_proj_eq_of_mutual_dep (Z' := pair2 E₀ E) (by prove_determined_by) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ normalizedSpecialization) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : ParameterSet s n C₀ p) {T : TowerConstants2 W n s.lam s.etaOfScale} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (SampleDomain → ZMod q) → W.M.F} (hS : TaggedSlotIndex T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 E → Uniform2 E' → norm2 (ρ • T.q j E ⊞₂ s.lambdaNNReal • partitionValue W E') ≤ D)
    (hν : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (projectedShift s.lambdaNNReal ρ yo E)) ≤ ν) :
    ApproxLe (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lambdaNNReal • T.G (j + 1) E) (projectedShift s.lambdaNNReal ρ yo) :=
    fun E' E hu => by
  obtain ⟨hEPrimeNondegenerate, hRep11, hRep12⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨X, hNondegX, iX⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  have hPair := nondegenerate_pair_linear_forms hNondegX hRep11 (indep_of_determined_right iX (snd_factors_through_pair _ _))
  obtain ⟨B, hNondegB2, hBIndepPair⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (hEPrimeNondegenerate.1.pair2 hPair.1)
  have symmetric2 := T.q_equivariant j hj
  have hValAux := nondegenerate_neg_lift_shift hPair
  set shiftedX := shift2 X fun ω => -lift2 E ω with hShiftedDef
  have hShiftedDetermined : determinedBy shiftedX (pair2 X E) := by rw [hShiftedDef]; prove_determined_by
  have step : ∀ {B₁ A : SampleDomain → ZMod (p ^ n)}, Uniform2 (pair2 B₁ A) → Indep (pair2 B₁ A) (pair2 X E) →
      dist (stabilizerProj (pair2 A E) ((ρ • T.q j B₁ ⊞₂ s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) ⊞₂ upperUnit s.lambdaNNReal ρ yo X E))
        (s.lambdaNNReal • T.G (j + 1) A ⊞₂ projectedShift s.lambdaNNReal ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) ⊞₂ upperUnit s.lambdaNNReal ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo shiftedX) ⊞₂ s.lambdaNNReal • partitionValue W (pair2 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} hIndepBA quotientMap2 => by
    obtain ⟨hNondegB, hIndepLeft, i₁⟩ := nondegenerate_pair_iff.1 hIndepBA
    obtain ⟨uS, hShiftIndep⟩ := shift hIndepLeft i₁.symm (factors_through_self B₁)
    have hScaledOutput := (symmetric2.outputNode _ hNondegB).smul ρ
    have hScaledPolar := (polar_partitionElement (W := W) uS.1).smul s.lambdaNNReal
    have hScaledQFixed : Invariant2 (pair2 B₁ A) (ρ • T.q j B₁) := fixed_smul_of_determined_by symmetric2.eqv hNondegB (fst_factors_through_pair _ _) ρ
    have hSmulFixed5 : Invariant2 (pair2 B₁ A) (s.lambdaNNReal • partitionValue W fun ω => A ω + B₁ ω) := fixed_smul_of_determined_by partitionElement_equivariant uS (by prove_determined_by) _
    have hxPolar := (invariantPart_and_polar_box_of_indep hShiftIndep.symm hScaledOutput (fixed_smul_of_determined_by symmetric2.eqv hNondegB (factors_through_self _) ρ) (fixed_smul (partitionElement_fixedByStabilizer uS.1) s.lambdaNNReal)).2 hScaledPolar
    constructor
    · have e := projected_shift_eq_of_pair (eqv_smul symmetric2.eqv ρ) s.lambdaNNReal (nondegenerate_pair_linear_forms hIndepLeft hNondegB i₁.symm)
      obtain ⟨n₄, hNodeSpec⟩ := T.scaled_q_bounds j hj ρ hρ A hIndepLeft
      have e' := projected_shift_eq_of_nondegenerate s.lambdaNNReal ρ hS.eqv hPair
      have := dist_proj_box_le_of_indep quotientMap2 (snd_factors_through_pair _ _) (snd_factors_through_pair _ _) (fixed_box hScaledQFixed hSmulFixed5) (shift_sum_fixed_by_pair s.lambdaNNReal ρ hS.eqv hPair) hxPolar (e ▸ n₄)
        (hD _ _ hNondegB uS) (e' ▸ hν E hRep11)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((dist_box_le_right _ _ _).trans (Real.le_sqrt_of_sq_le hNodeSpec)))
    · rw [upperUnit, ← (indep_product_formulas quotientMap2 hScaledOutput hScaledPolar hxPolar hScaledQFixed hSmulFixed5 (fixed_smul_of_determined_by hS.eqv hValAux hShiftedDetermined ρ)
        (fixed_smul_of_determined_by partitionElement_equivariant hNondegX (fst_factors_through_pair _ _) _)).2.2, (partitionElement_pair_of_indep (quotientMap2.mono (by prove_determined_by) (fst_factors_through_pair _ _))).1, smul_box,
        smul_box]
  have i₀ : Indep (pair2 B E') (pair2 X E) := (hBIndepPair.box_assoc2 (iX.box_assoc2 hRep12).2).1
  have u₀ := nondegenerate_pair_linear_forms hNondegB2 hEPrimeNondegenerate (indep_of_determined_right hBIndepPair (fst_factors_through_pair _ _))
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
  have normalizedSpecialization : dist (ρ • (T.q j (fun ω => B ω + (project2 _ (lift2 X) ω - E ω)) ⊞₂ yo shiftedX) ⊞₂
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
    ((add_le_add (add_le_add a₁ ((dist_proj_le2 _ _ _).trans normalizedSpecialization)) a₀).trans_eq (by ring))

theorem dist_proj_to_projected_shift_le (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : TowerShiftBounds T j δ m yo) {q' : ℕ} [NeZero q']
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
