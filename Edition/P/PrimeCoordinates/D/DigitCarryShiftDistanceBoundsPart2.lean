/- Reading edition
Uses an independence-based reassociation of box sums to show that shifting a generator by
multiples of p, or by high powers of p, moves it only a controlled distance.
-/

module

public import P.PrimeCoordinates.S.ScaleParameterSetConstraintsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : ParameterSet s n C₀ p) {T : TowerConstants2 W n s.lam s.etaOfScale} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F}
  (hS : TaggedSlotIndex T j δ yo) (hP : ApproxPrimeShift T s j δ q' yo)
  (eventually_sizeParams_of_large_radius : ∀ Y : SampleDomain → ZMod q', Uniform2 Y →
    ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ prob (fun ω => E ω ≠ project2 _ (lift2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem box_reassoc_of_indep {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [box_comm y x, ← (dist_box_and_assoc_of_indep hi hN hx hy hy').2, box_interchange_of_indep hi hN hx hy hy']

include h hq hS hP eventually_sizeParams_of_large_radius
theorem exists_independent_shift_comparison {Δ : Type} {X₁ : SampleDomain → ZMod q} {A : SampleDomain → Δ} {Z : SampleDomain → ℤ} (hX : Uniform2 X₁)
    (hi : Indep X₁ A) (hDataZ : determinedBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (hRatioLeInvPow : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : SampleDomain → ZMod q) (E : SampleDomain → ZMod (p ^ n)), Uniform2 X ∧ Uniform2 E ∧ Indep X (pair2 E A) ∧
      Indep E (pair2 X₁ A) ∧
      dist (yo (shift2 X₁ fun ω => p * Z ω) ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j (shift2 E Z))
        (yo X ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j (shift2 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E) (yo X ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, hRoundedFour⟩, ⟨-, hRoundedThree⟩, ⟨-, hRoundedTwo⟩⟩ := And.intro (h.exists_rounded_average 4) (And.intro (h.exists_rounded_average 3) (h.exists_rounded_average 2))
  obtain ⟨Y, hY, iY⟩ := exists_nondegenerate_indep (ZMod q') (hi.1.pair2 hi.2.1)
  obtain ⟨E₀, hSizeParams, hRadiusCondition⟩ := eventually_sizeParams_of_large_radius Y hY
  obtain ⟨E, hRep11, hIndepE6, hE⟩ := exists_indep_coupling_le_error iY (V := project2 (p ^ n) (lift2 Y)) (by prove_determined_by) hSizeParams
  have hIndepYA : Indep Y A := indep_of_determined_left (indep_of_determined_right hIndepE6 (snd_factors_through_pair X₁ A)) (snd_factors_through_pair E Y)
  have hIndepEPair : Indep E (pair2 X₁ A) := indep_of_determined_left hIndepE6 (fst_factors_through_pair E Y)
  have hShiftYDetermined : determinedBy (shift2 Y Z) (pair2 (pair2 E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [shift2, e1, hDataZ ω ω' (congrArg Prod.snd e)]
  set X := shift2 X₁ fun ω => -(p * lift2 Y ω) with hX'
  obtain ⟨hNondegX, iX⟩ := nondegenerate_indep_integer_shift (V := fun ω => -(p * lift2 Y ω)) hX
    (indep_pair_rotate (indep_of_determined_right hIndepE6 (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))) hi.symm) (by prove_determined_by)
  have wrap := shift_wraparound_prob_le hY (indep_of_determined_right hIndepYA hDataZ) hm
  have hShiftErrorBound : PrimePowerApproximation s (shift2 E Z) (lift2 (shift2 Y Z)) := by
    refine ⟨(nondegenerate_indep_integer_shift hRep11 (indep_of_determined_right hIndepEPair (snd_factors_through_pair X₁ A)) hDataZ).1,
      (event_measure_le_add_of_imp_or (hE.trans hRadiusCondition) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show shift2 E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show project2 (p ^ n) (lift2 (shift2 Y Z)) ω = ((lift2 (shift2 Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [project2]
  have u1 := (nondegenerate_indep_integer_shift (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hDataZ ω ω' e]).1
  have hShiftLift := (nondegenerate_indep_integer_shift (V := fun ω => p * lift2 (shift2 Y Z) ω) hNondegX (indep_of_determined_right iX hShiftYDetermined)
    fun ω ω' e => by simp only [lift2, e]).1
  have hUpperEstimate := controlled_approx_of_same_point h.two_le_J hq hS.eqv hS.up u1 hShiftLift <| (prob_mono fun ω hNotMem hC => hNotMem (by
    simp only [shift2]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, hNondegX, hRep11, indep_of_determined_right iX (pair_determinedBy_restrict_union (determined_by_trans (fst_factors_through_pair E Y) (fst_factors_through_pair _ A))
    (snd_factors_through_pair _ A)), hIndepEPair, ((dist_triangle _ _ _).trans
    (add_le_add ((dist_box_le_right _ _ _).trans hUpperEstimate)
    (hP X _ _ (nondegenerate_pair_linear_forms hNondegX (nondegenerate_indep_integer_shift hY hIndepYA hDataZ).1 (indep_of_determined_right iX hShiftYDetermined)) hShiftErrorBound))).trans ?_, ?_⟩
  · linarith [h.four_mul_scale_bound_le_one h.upper_scale_bounds.2]
  · have k := hP X Y E (nondegenerate_pair_linear_forms hNondegX hY (indep_of_determined_right iX (determined_by_trans (snd_factors_through_pair E Y)
      (fst_factors_through_pair _ A)))) ⟨hRep11, (hE.trans hRadiusCondition).trans (by linarith)⟩
    rwa [show (shift2 X fun ω => p * lift2 Y ω) = X₁ by
      funext ω; simp only [hX', shift2]; push_cast; ring] at k

include hj
theorem dist_prime_power_shift_le {m : ℝ} (hRatioLeInvPow : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : SampleDomain → ZMod q} {V : SampleDomain → ℤ}
    (hX : Uniform2 X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (shift2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, hNondegX, hRep11, -, hIndep37, h1, h2⟩ := exists_independent_shift_comparison h hq hS hP eventually_sizeParams_of_large_radius (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) hRatioLeInvPow
  have hEPrimeNondegenerate := (nondegenerate_indep_integer_shift (V := fun ω => V ω / p) hRep11 (indep_of_determined_right hIndep37 (snd_factors_through_pair X₁ V))
    fun ω ω' e => by simp only [e]).1
  have hGShiftEq : T.G j (shift2 E fun ω => V ω / p) = T.G j E := T.G_eq_of_congr j hj.le _ _ hEPrimeNondegenerate hRep11 fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show shift2 E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [shift2], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (shift2 X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), hGShiftEq] at h1
  have symmetric2 := T.up_symmetric j hj.le
  rw [← (dist_box_and_assoc_of_indep hIndep37 ((symmetric2.outputNode E hRep11).smul _) (fixed_smul_of_determined_by symmetric2.eqv hRep11 (factors_through_self _) _)
    ((hS.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_indep_integer_shift hX hi (factors_through_self V)).1).mono (by prove_determined_by))
    ((hS.eqv.perm_apply_eq_of_fixes_torsion hX).mono (fst_factors_through_pair _ _))).1, box_comm _ (yo (shift2 X₁ V)), box_comm _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem dist_neg_prime_lift_shift_box_le (hRatioLeInvPow : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : SampleDomain → ZMod q}
    {E' : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 X₁ E')) :
    dist (yo (shift2 X₁ fun ω => -(p * lift2 E' ω)) ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E')
      (yo X₁ ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hNondegPairFst, hEPrimeNondegenerate, hPairCondition⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨X, E, hNondegX, hRep11, iX, hIndep37, h1, h2⟩ := exists_independent_shift_comparison h hq hS hP eventually_sizeParams_of_large_radius (Z := fun ω => -lift2 E' ω) hNondegPairFst
    hPairCondition (by prove_determined_by) (fun ω => by simpa using abs_integerLift_le_modulus E' ω) hRatioLeInvPow
  simp only [mul_neg] at h1
  set D := shift2 E fun ω => -lift2 E' ω with hD
  have symmetric2 := T.up_symmetric j hj.le
  have hNegLiftShift := nondegenerate_indep_integer_shift (V := fun ω => -lift2 E' ω) hRep11 hIndep37 (by prove_determined_by)
  have hDIndepPair : Indep D (pair2 X E') :=
    indep_pair_rotate (indep_of_determined_right iX (by rw [hD]; prove_determined_by)) (indep_of_determined_right hNegLiftShift.2 (snd_factors_through_pair _ _)).symm
  have hEIndepPair2 : Indep E (pair2 X E') :=
    indep_pair_rotate (indep_of_determined_right iX (by prove_determined_by)) (indep_of_determined_right hIndep37 (snd_factors_through_pair X₁ E')).symm
  have hScaledSymmE := (symmetric2.outputNode E hRep11).smul (upperScaleNN s.etaOfScale s.lam)
  have hScaledSymmD := (symmetric2.outputNode D hNegLiftShift.1).smul (upperScaleNN s.etaOfScale s.lam)
  have hScaledEquivE := fixed_smul_of_determined_by symmetric2.eqv hRep11 (factors_through_self _) (upperScaleNN s.etaOfScale s.lam)
  have hScaledEquivD := fixed_smul_of_determined_by symmetric2.eqv hNegLiftShift.1 (factors_through_self _) (upperScaleNN s.etaOfScale s.lam)
  have f1 := (fixed_smul_of_determined_by symmetric2.eqv hEPrimeNondegenerate (factors_through_self _) (upperScaleNN s.etaOfScale s.lam)).mono (snd_factors_through_pair X₁ E')
  have f2 := (fixed_smul_of_determined_by symmetric2.eqv hEPrimeNondegenerate (factors_through_self _) (upperScaleNN s.etaOfScale s.lam)).mono (snd_factors_through_pair X E')
  have fa := (hS.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_indep_integer_shift (V := fun ω => -(p * lift2 E' ω)) hNondegPairFst hPairCondition (by prove_determined_by)).1).mono
    (by prove_determined_by : determinedBy (shift2 X₁ fun ω => -(p * lift2 E' ω)) (pair2 X₁ E'))
  have fb := (hS.eqv.perm_apply_eq_of_fixes_torsion hNondegX).mono (fst_factors_through_pair X E')
  have hEquivPair := (hS.eqv.perm_apply_eq_of_fixes_torsion hNondegPairFst).mono (fst_factors_through_pair X₁ E')
  have fl : upperScaleNN s.etaOfScale s.lam • T.G j D ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E' =
      upperScaleNN s.etaOfScale s.lam • T.G j E ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E' := by
    rw [← smul_box, ← smul_box,
      ← T.G_le_self j hj.le D E' (nondegenerate_pair_linear_forms hNegLiftShift.1 hEPrimeNondegenerate (indep_of_determined_right hNegLiftShift.2 (snd_factors_through_pair _ _)))]
    congr 3
    funext ω
    simp [hD, shift2, integer_lift_cast_eq]
  have hShiftedBox := dist_box_le_right (yo (shift2 X₁ fun ω => -(p * lift2 E' ω)) ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j D)
    (yo X ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j D) (upperScaleNN s.etaOfScale s.lam • T.G j E')
  rw [box_reassoc_of_indep hNegLiftShift.2 hScaledSymmD hScaledEquivD fa f1, box_reassoc_of_indep hDIndepPair hScaledSymmD hScaledEquivD fb f2, fl] at hShiftedBox
  have hOriginalBox := dist_box_le_right (yo X₁ ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E)
    (yo X ⊞₂ upperScaleNN s.etaOfScale s.lam • T.G j E) (upperScaleNN s.etaOfScale s.lam • T.G j E')
  rw [box_reassoc_of_indep hIndep37 hScaledSymmE hScaledEquivE hEquivPair f1, box_reassoc_of_indep hEIndepPair2 hScaledSymmE hScaledEquivE fb f2] at hOriginalBox
  rw [← (dist_box_and_assoc_of_indep hIndep37 hScaledSymmE hScaledEquivE (fixed_box fa f1) (fixed_box hEquivPair f1)).1, box_interchange_of_indep hIndep37 hScaledSymmE hScaledEquivE fa f1,
    box_interchange_of_indep hIndep37 hScaledSymmE hScaledEquivE hEquivPair f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (hShiftedBox.trans h1) (hOriginalBox.trans h2))).trans
    (by linarith)

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
