/- Reading edition
Combines shift-invariance and fixed-projection estimates to show approximate equality
between an equivariant family and the tower terms at high and low scales. It also bounds
projected upper units against residue projections.
-/

module

public import P.PrimeCoordinates.P.ProjectedShiftUpperUnitConstructionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstants2 W n lam η} {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : ApproxLe δ₁ yh fun E => lam.toNNReal • partitionValue W E)
    (remaining_condition : ∀ E E', Uniform2 (pair2 E E') →
      dist (c • T.G j E' ⊞₂ yh (linearCombo E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 E → Uniform2 E' →
      norm2 (lam.toNNReal • partitionValue W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, Uniform2 E → norm2 (fixedProj (yh E)) ≤ ν) :
    ApproxLe (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨hRep11, hEPrimeNondeg, hEEPrimeIndep⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨E'', hEDoublePrimeNondeg, i''⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) hu.1
  have i₁ := indep_pair_rotate i'' hEEPrimeIndep
  have hFirstProjIndep := indep_of_determined_right i'' (fst_factors_through_pair _ _)
  obtain ⟨hComboNondeg, iL⟩ : Uniform2 (linearCombo E' E'' p) ∧ Indep (linearCombo E' E'' p) (pair2 E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) hEPrimeNondeg i₁ (by prove_determined_by)
  have hComboProjIndep := indep_of_determined_right iL (fst_factors_through_pair _ _)
  have i₂ := indep_pair_rotate i₁ hFirstProjIndep
  have i₃ := indep_pair_rotate iL hFirstProjIndep
  obtain ⟨hIndepLeft, iA⟩ := shift hRep11 i₂ (fst_factors_through_pair E' E'')
  obtain ⟨hNondegLeft5, hComboProjIndep2⟩ := shift hRep11 i₃ (fst_factors_through_pair (linearCombo E' E'' p) E'')
  have hPairDeterminedByCombo : determinedBy (pair2 (linearCombo E' E'' p) E'') (pair2 E' E'') := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e ⊢
    simp [linearCombo, e.1, e.2]
  have hIndep61 := indep_of_determined_right iA hPairDeterminedByCombo
  have hRotatedPairIndep := indep_pair_rotate (indep_pair_rotate hIndep61 hComboProjIndep) (indep_of_determined_right hIndep61 (fst_factors_through_pair _ _))
  have hRotatedBPairIndep := indep_pair_rotate (indep_pair_rotate hComboProjIndep2 hComboProjIndep) (indep_of_determined_right hComboProjIndep2 (fst_factors_through_pair _ _))
  have hBProjIndep := indep_of_determined_right (indep_pair_rotate hComboProjIndep2 hComboProjIndep) (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have hEProjIndep := indep_of_determined_right (indep_pair_rotate i₃ hComboProjIndep) (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have hScaledPartition := (polar_partitionElement (W := W) hComboNondeg.1).smul lam.toNNReal
  have hGAtJ := T.up_symmetric j hj.le
  have hScaledGOutput := (hGAtJ.outputNode _ hEDoublePrimeNondeg).smul c
  have hComboPairCase : ∀ A, Uniform2 A → Indep (linearCombo E' E'' p) (pair2 E'' A) →
      lam.toNNReal • partitionValue W (linearCombo E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • partitionValue W (linearCombo E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A hIndepLeft hi =>
    (dist_box_and_assoc_of_indep hi hScaledPartition (fixed_smul (partitionElement_fixedByStabilizer hComboNondeg.1) _) (fixed_smul_of_determined_by hGAtJ.eqv hEDoublePrimeNondeg (fst_factors_through_pair _ _) c)
      ((hy.perm_apply_eq_of_fixes_torsion hIndepLeft).mono (snd_factors_through_pair _ _))).2
  have hDoublePrimePairCase : ∀ A, Uniform2 A → Indep E'' (pair2 (linearCombo E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • partitionValue W (linearCombo E' E'' p)) =
        (lam.toNNReal • partitionValue W (linearCombo E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A hIndepLeft hi => by
    rw [box_comm (yh A), (dist_box_and_assoc_of_indep hi hScaledGOutput (fixed_smul_of_determined_by hGAtJ.eqv hEDoublePrimeNondeg (factors_through_self _) c)
      (fixed_smul ((partitionElement_fixedByStabilizer hComboNondeg.1).mono (fst_factors_through_pair _ _)) _) ((hy.perm_apply_eq_of_fixes_torsion hIndepLeft).mono (snd_factors_through_pair _ _))).2,
      box_comm (c • T.G j E'')]
  have line := T.stabilizerProj_eq_smul_f j hj c hc E' E'' (nondegenerate_pair_linear_forms hEPrimeNondeg hEDoublePrimeNondeg (indep_of_determined_right i₁ (fst_factors_through_pair _ _)))
  have fx := fixed_box (fixed_smul ((partitionElement_fixedByStabilizer hComboNondeg.1).mono (determined_by_trans (fst_factors_through_pair _ _) hPairDeterminedByCombo)) lam.toNNReal)
      (fixed_smul_of_determined_by hGAtJ.eqv hEDoublePrimeNondeg (snd_factors_through_pair _ _) c)
  have hComboAux := (invariantPart_and_polar_box_of_indep hComboProjIndep hScaledPartition (fixed_smul (partitionElement_fixedByStabilizer hComboNondeg.1) _)
    (fixed_smul_of_determined_by hGAtJ.eqv hEDoublePrimeNondeg (factors_through_self _) c)).2 hScaledGOutput
  have hComboInFixedPolar : InFixedPolar (stabilizerProj E' (lam.toNNReal • partitionValue W (linearCombo E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.prepend_digit_symmetric j hj).outputNode _ hEPrimeNondeg).smul _
  have proj : ∀ A, Uniform2 A → Indep (pair2 E' E'') A →
      dist (stabilizerProj (pair2 E' A) ((lam.toNNReal • partitionValue W (linearCombo E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A hIndepLeft hi => by
    have := dist_proj_box_le_of_indep (D := D) (ν := ν) hi (fst_factors_through_pair E' E'') (factors_through_self A) fx
      (hy.perm_apply_eq_of_fixes_torsion hIndepLeft) hComboAux hComboInFixedPolar
      (hD _ _ hComboNondeg hEDoublePrimeNondeg) (by rw [stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hIndepLeft)]; exact hν A hIndepLeft)
    rwa [line, stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hIndepLeft)] at this
  have part : determinedBy (pair2 E' E) (pair2 E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ hIndepLeft iA.symm
  rw [stabilizer_proj_eq_of_mutual_dep (by prove_determined_by) part] at d₁
  have d₂ := proj E hRep11 i₂.symm
  have hδ₂ := dist_nonneg.trans (remaining_condition E E'' (nondegenerate_pair_linear_forms hRep11 hEDoublePrimeNondeg hFirstProjIndep.symm))
  rw [box_comm (yh _), box_comm (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((dist_proj_le2 (pair2 E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have hLinearComboAdd : linearCombo (fun ω => E ω + E' ω) E'' p = fun ω => E ω + linearCombo E' E'' p ω :=
    funext fun ω => by simp only [linearCombo]; ring
  have hPairAux := remaining_condition _ _ (nondegenerate_pair_linear_forms hIndepLeft hEDoublePrimeNondeg (indep_of_determined_right iA (snd_factors_through_pair _ _)))
  rw [hLinearComboAdd] at hPairAux
  have liftLie := up E (linearCombo E' E'' p) (nondegenerate_pair_linear_forms hRep11 hComboNondeg (indep_of_determined_right i₃ (fst_factors_through_pair _ _)))
  rw [← hComboPairCase _ hIndepLeft hRotatedPairIndep, ← hDoublePrimePairCase E hRep11 hEProjIndep]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((dist_box_le_left _ _ _).trans ((dist_comm _ _).trans_le hPairAux))
    (show _ ≤ δ₁ by rw [hComboPairCase _ hNondegLeft5 hRotatedBPairIndep, ← hDoublePrimePairCase _ hNondegLeft5 hBProjIndep]; exact (dist_box_le_left _ _ _).trans liftLie)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : ParameterSet s n C₀ p) {T : TowerConstants2 W n s.lam s.etaOfScale} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (SampleDomain → ZMod q) → W.M.F} (hS : TaggedSlotIndex T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 E → Uniform2 E' → norm2 (ρ • T.q j E ⊞₂ s.lambdaNNReal • partitionValue W E') ≤ D)
    (hν : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (projectedShift s.lambdaNNReal ρ yo E)) ≤ ν) :
    ApproxLe (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.lambdaNNReal • T.G (j + 1) E) (projectedShift s.lambdaNNReal ρ yo) := by
  intro A B hu
  simp only [Sc.lambdaNNReal] at hD hν ⊢
  obtain ⟨hIndepLeft, hNondegLeft5, hPairIndep⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨W', hWPrimeNondeg, hWPrimeIndep⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  obtain ⟨C₀, hCZeroNondeg, iC⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (hWPrimeNondeg.1.pair2 hu.1)
  have hWPrimeBIndep : Indep W' B := indep_of_determined_right hWPrimeIndep (snd_factors_through_pair _ _)
  have hNondegX := nondegenerate_indep_integer_shift (V := lift2 B) hWPrimeNondeg hWPrimeBIndep (by prove_determined_by)
  have hXLocalAux := nondegenerate_pair_linear_forms hNondegX.1 hNondegLeft5 hNondegX.2
  have hIndep61 := indep_pair_rotate (indep_of_determined_right hWPrimeIndep (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))) hPairIndep.symm
  obtain ⟨uS, hShiftIndep⟩ := shift hIndepLeft hIndep61 (snd_factors_through_pair W' B)
  obtain ⟨hNondegB4, hIndepRight⟩ := shift (f := fun ω => ((shift2 W' (lift2 B) ω).val - B ω : ZMod (p ^ n))) hCZeroNondeg iC
    fun ω ω' e => by simp only [pair2, Prod.mk.injEq] at e; simp only [shift2, lift2, e.1, e.2.2]
  obtain ⟨hShiftNondeg, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) hCZeroNondeg
    (indep_of_determined_right iC (fst_factors_through_pair _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : SampleDomain → ZMod (p ^ n)}, Indep C' (pair2 A' (pair2 W' B)) → Indep A' (pair2 W' B) →
      Indep (pair2 A' C') (pair2 W' B) := fun h h' =>
    indep_of_determined_left (h.box_assoc2 h').1 (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have b₀ := base (indep_of_determined_right iC (by prove_determined_by)) hIndep61
  have b₁ := base (indep_of_determined_right hIndepRight (by prove_determined_by)) hShiftIndep
  have hRhoCond := T.scaled_q_bounds j hj ρ hρ
  have hJCond := T.q_equivariant j hj
  have side : ∀ A' C', Uniform2 A' → Uniform2 C' → Indep A' C' → Indep (pair2 A' C') (pair2 W' B) →
      dist (meet2 W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ projectedShift s.lam.toNNReal ρ yo B)
        (stabilizerProj (pair2 A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • partitionValue W fun ω => A' ω + C' ω) ⊞₂
          upperUnit s.lam.toNNReal ρ yo (shift2 W' (lift2 B)) B)) ≤
          √(2 * D * ν) := fun A' C' hNondegA hNondegC2 hValAC b => by
    obtain ⟨hShiftNondeg3, hShift12⟩ := shift hNondegA hValAC (factors_through_self C')
    have hScaledEquivAux := projected_shift_eq_of_pair (eqv_smul hJCond.eqv ρ) s.lam.toNNReal (nondegenerate_pair_linear_forms hNondegA hNondegC2 hValAC)
    have := dist_proj_box_le_of_indep (D := D) (ν := ν) (indep_of_determined_right b (by prove_determined_by))
      (fst_factors_through_pair A' C') (snd_factors_through_pair _ B)
      (fixed_box (fixed_smul_of_determined_by hJCond.eqv hNondegC2 (snd_factors_through_pair _ _) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hShiftNondeg3 (by prove_determined_by) _))
      (shift_sum_fixed_by_pair _ ρ hS.eqv hXLocalAux) ((invariantPart_and_polar_box_of_indep hShift12.symm ((hJCond.outputNode _ hNondegC2).smul ρ)
        (fixed_smul_of_determined_by hJCond.eqv hNondegC2 (factors_through_self _) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hShiftNondeg3 (factors_through_self _) _)).2
          ((polar_partitionElement hShiftNondeg3.1).smul _))
      (by have := (hRhoCond A' hNondegA).1; rwa [hScaledEquivAux] at this) (hD _ _ hNondegC2 hShiftNondeg3)
      (by have := hν B hNondegLeft5; rwa [projected_shift_eq_of_nondegenerate _ ρ hS.eqv hXLocalAux] at this)
    rw [dist_comm, hScaledEquivAux, projected_shift_eq_of_nondegenerate _ ρ hS.eqv hXLocalAux]
    exact this
  have d₀ := side A C₀ hIndepLeft hCZeroNondeg (indep_of_determined_right iC (by prove_determined_by)).symm b₀
  have d₁ := side _ _ uS hNondegB4 (indep_of_determined_right hIndepRight (by prove_determined_by)).symm b₁
  rw [stabilizer_proj_eq_of_mutual_dep (Z := pair2 (fun ω => A ω + B ω) B) (Z' := pair2 A B) (by prove_determined_by) (fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have hIndepPairCase : ∀ A' C', Uniform2 A' → Uniform2 C' → Indep A' C' →
      Indep (pair2 A' C') (pair2 W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • partitionValue W fun ω => A' ω + C' ω) ⊞₂
          upperUnit s.lam.toNNReal ρ yo (shift2 W' (lift2 B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • partitionValue W (pair2 (fun ω => A' ω + C' ω) (shift2 W' (lift2 B))) :=
      fun A' C' hNondegA hNondegC2 hValAC b => by
    obtain ⟨hShiftNondeg3, hShift12⟩ := shift hNondegA hValAC (factors_through_self C')
    have i := indep_of_determined_right (indep_of_determined_left b
      (by prove_determined_by : determinedBy (pair2 C' fun ω => A' ω + C' ω) (pair2 A' C')))
      (by prove_determined_by : determinedBy (pair2 W' (shift2 W' (lift2 B))) (pair2 W' B))
    have hW : shift2 (shift2 W' (lift2 B)) (fun ω => -lift2 B ω) = W' :=
      funext fun ω => by simp only [shift2]; push_cast; ring
    rw [upperUnit, hW, ← (indep_product_formulas i ((hJCond.outputNode _ hNondegC2).smul ρ) ((polar_partitionElement hShiftNondeg3.1).smul _)
      ((invariantPart_and_polar_box_of_indep hShift12.symm ((hJCond.outputNode _ hNondegC2).smul ρ) (fixed_smul_of_determined_by hJCond.eqv hNondegC2 (factors_through_self _) ρ)
        (fixed_smul_of_determined_by partitionElement_equivariant hShiftNondeg3 (factors_through_self _) _)).2 ((polar_partitionElement hShiftNondeg3.1).smul _))
      (fixed_smul_of_determined_by hJCond.eqv hNondegC2 (fst_factors_through_pair _ _) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hShiftNondeg3 (snd_factors_through_pair _ _) _)
      (fixed_smul_of_determined_by hS.eqv hWPrimeNondeg (fst_factors_through_pair _ _) ρ) (fixed_smul_of_determined_by partitionElement_equivariant hNondegX.1 (snd_factors_through_pair _ _) _)).2.2,
      ← smul_box, ← smul_box,
      ← (partitionElement_pair_of_indep (indep_of_determined_right (indep_of_determined_left i (snd_factors_through_pair _ _)) (snd_factors_through_pair _ _))).1]
  have hF : partitionValue W (pair2 (fun ω => A ω + B ω + (C₀ ω + ((shift2 W' (lift2 B) ω).val - B ω : ZMod (p ^ n))))
      (shift2 W' (lift2 B))) =
      partitionValue W (pair2 (fun ω => A ω + C₀ ω) (shift2 W' (lift2 B))) := by
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [pair2, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (dist_proj_le2 (pair2 A B) _ _).trans_eq (congrArg₂ dist
    (hIndepPairCase _ _ uS hNondegB4 (indep_of_determined_right hIndepRight (by prove_determined_by)).symm b₁)
    (hIndepPairCase A C₀ hIndepLeft hCZeroNondeg (indep_of_determined_right iC (by prove_determined_by)).symm b₀))
  rw [hF] at core
  have hProd5 := controlled_approx_of_same_point (by linarith [h.powerBound3]) h.log_card_prime_power_le_J hJCond.eqv (app_le_app_iff.1 (T.q_le_integrated_column_dimension j hj)) hNondegB4 hShiftNondeg
    ((prob_mono (B := fun ω => lift2 (shift2 W' (lift2 B)) ω ≠ lift2 W' ω + lift2 B ω) fun ω hNonzero heq => hNonzero (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [lift2, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((shift_wraparound_prob_le (V := lift2 B) hWPrimeNondeg (indep_of_determined_right hWPrimeBIndep (by prove_determined_by)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast abs_integerLift_le_modulus B ω).trans (hPowLe23.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.powerBound3]))
          (inv_le_one_of_one_le₀ (by linarith [h.powerBound3])) (by norm_num)))))
  have kw := h.four_mul_scale_bound_le_one h.upper_scale_bounds.2
  have hDistLeDeltaAddOne : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((dist_box_le_right _ _ (yo W')).trans hProd5)
    (hS.down2 W' hWPrimeNondeg C₀ hCZeroNondeg (indep_of_determined_right iC (fst_factors_through_pair _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (hRhoCond _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (hRhoCond A hIndepLeft).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_box_le_right _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((dist_box_le_right _ _ _).trans
      ((MetricCone.dist_smul_smul _ _ _).trans_le (mul_le_mul_of_nonneg_left hDistLeDeltaAddOne ρ.coe_nonneg))))) d₀)))
        ((dist_box_le_right _ _ _).trans g₀)).trans_eq (by ring))

theorem dist_proj_to_projected_shift_le (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : TowerShiftBounds T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} {E : SampleDomain → ZMod (p ^ n)}
    (hNondegX : Uniform2 X) (hRep11 : Uniform2 E) (hi : Indep X (pair2 E X'))
    (hat : prob (fun ω => E ω ≠ project2 _ (lift2 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabilizerProj X' (ρ • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))) (projectedShift s.lambdaNNReal ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨hYCond, iY⟩ := nondegenerate_indep_integer_shift (V := lift2 X') hNondegX hi (by prove_determined_by)
  have hPairForms := nondegenerate_pair_linear_forms hYCond hRep11 (indep_of_determined_right iY (fst_factors_through_pair _ _))
  rw [projected_shift_eq_of_nondegenerate s.lambdaNNReal ρ hS.eqv hPairForms, ← stabilizer_proj_eq_of_indep iY (fst_factors_through_pair E X') (shift_sum_fixed_by_pair s.lambdaNNReal ρ hS.eqv hPairForms), upperUnit,
    ← stabilizer_proj_eq_of_indep hi (snd_factors_through_pair E X') (fixed_box (fixed_smul_of_determined_by hS.eqv hNondegX (fst_factors_through_pair _ _) ρ)
      (fixed_smul_of_determined_by partitionElement_equivariant hYCond (by prove_determined_by) s.lambdaNNReal))]
  refine (dist_proj_le2 _ _ _).trans ((dist_box_le_right _ _ _).trans ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show shift2 (shift2 X (lift2 X')) (fun ω => -lift2 E ω) =
    shift2 X (fun ω => lift2 X' ω - lift2 E ω) from funext fun ω => by simp only [shift2]; push_cast; ring]
  have remaining_condition := hP.one X (fun ω => lift2 X' ω - lift2 (project2 (p ^ n) (lift2 X')) ω) hNondegX
    (indep_of_determined_right hi (by prove_determined_by)) fun ω => by
    have h₁ : (lift2 (project2 (p ^ n) (lift2 X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, integer_lift_cast_eq]
      simp [project2]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [integer_lift_le_modulus X' ω, integer_lift_nonneg (project2 (p ^ n) (lift2 X')) ω, integer_lift_nonneg X' ω]
  have hProd5 := controlled_approx_of_same_point (by linarith [h.powerBound3]) hq hS.eqv hS.up
    (nondegenerate_indep_integer_shift (V := (fun ω => lift2 X' ω - lift2 (project2 (p ^ n) (lift2 X')) ω)) hNondegX hi (by prove_determined_by)).1
    (nondegenerate_indep_integer_shift (V := (fun ω => lift2 X' ω - lift2 E ω)) hNondegX hi (by prove_determined_by)).1
    ((prob_mono fun ω hNonzero heq => hNonzero (by simp only [shift2, lift2, heq])).trans hat)
  have kw := h.four_mul_scale_bound_le_one h.upper_scale_bounds.2
  have := dist_triangle (yo X) (yo (shift2 X (fun ω => lift2 X' ω - lift2 (project2 (p ^ n) (lift2 X')) ω)))
    (yo (shift2 X (fun ω => lift2 X' ω - lift2 E ω)))
  rw [dist_comm] at remaining_condition
  linarith

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
