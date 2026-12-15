/- Reading edition
Projects shifted equivariant families onto independent residue variables and compares
partition elements of nearly equal variables. It combines these estimates to approximate
projected sums by the next tower level and to split mixed residues.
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
  (h : ParameterSet s n C₀ p)

omit [NeZero p] in
theorem stabilizer_proj_sub_box_add_partition {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (SampleDomain → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : SampleDomain → Γ} {Q : SampleDomain → Δ} (hu : Uniform2 (pair2 E Q)) (hL : Uniform2 L)
    (hi : Indep (pair2 E Q) L) :
    stabilizerProj L (y (fun ω => E ω - L ω) ⊞₂ l • partitionValue W (pair2 E Q)) = meet2 W l y L := by
  obtain ⟨hNondegE6, hEAux, hIndepEQ⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨uD, huDSpec⟩ := nondegenerate_indep_sub hNondegE6 (hi.mono (fst_factors_through_pair E Q) (factors_through_self L)) (factors_through_self L)
  have hQIndepPair : Indep Q (pair2 L E) := (hi.symm.box_assoc2 hIndepEQ).1.symm
  have weightedDirectionalDerivative : determinedBy (fun ω => E ω - L ω) (pair2 L E) := by prove_determined_by
  have hSmulPartitionProperty : InFixedPolar (l • partitionValue W Q) := (polar_partitionElement hEAux.1).smul l
  have hFixedSmulQ : Invariant2 Q (l • partitionValue W Q) := fixed_smul (partitionElement_fixedByStabilizer hEAux.1) l
  have hPairSubProperty : Invariant2 (pair2 L E) (y fun ω => E ω - L ω) := (hy.perm_apply_eq_of_fixes_torsion uD).mono weightedDirectionalDerivative
  have hPairSmulProperty : Invariant2 (pair2 L E) (l • partitionValue W E) := fixed_smul ((partitionElement_fixedByStabilizer hNondegE6.1).mono (snd_factors_through_pair L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(partitionElement_pair_of_indep hIndepEQ).1, smul_box, box_comm (l • partitionValue W E), ← box_interchange_of_indep hQIndepPair hSmulPartitionProperty hFixedSmulQ hPairSubProperty hPairSmulProperty,
    proj_box_eq_of_indep hQIndepPair (fst_factors_through_pair L E) hSmulPartitionProperty hFixedSmulQ (fixed_box hPairSubProperty hPairSmulProperty), projected_shift_eq_of_pair hy l (nondegenerate_pair_linear_forms hL uD huDSpec.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem dist_partition_pair_le_of_lift_error {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : SampleDomain → ZMod q}
    {E : SampleDomain → ZMod m} {Q : SampleDomain → Fin (q / m)} (hX : Loc X) (hu : Loc (pair2 E Q))
    (hpr : prob (fun ω => lift2 X ω ≠ lift2 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (partitionValue W X) (partitionValue W (pair2 E Q)) ≤ 2 * ackermannBound2 s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : SampleDomain → ZMod q := fun ω => (f (pair2 E Q ω) : ZMod q)
  have hPairPartitionEq : partitionValue W (pair2 E Q) = partitionValue W Z := by
    refine partitionElement_eq_of_refines (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (pair2 E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : SampleDomain → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [hPairPartitionEq]
  refine dist_partition_le_of_disagreement (by linarith [h.powerBound3]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((prob_mono fun ω hNe heq => hNe ?_).trans hpr)
  rw [← integer_lift_cast_eq X ω, heq]; simp [Z, f, lift2]

theorem is_unit_of_componentwise_is_unit {T : TowerConstants2 W n s.lam s.etaOfScale} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (hPowLe23 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hRhoLeLam : ρ ≤ s.lam)
    {X' : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (hRatioLe9 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : SampleDomain → ZMod (p ^ n)}
    (hNondegXZero : Uniform2 X₀)
    (hXZeroIndep : prob (fun ω => X₀ ω ≠ project2 _ (lift2 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hNondegL : Uniform2 L₀)
    (hLZeroIndep : prob (fun ω => L₀ ω ≠ project2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, PrimePowerApproximation s E₀ (lift2 X') ∧ ∀ E, PrimePowerApproximation s E V →
      dist (stabilizerProj V (ρ • T.q j E₀ ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X' V))) (s.lambdaNNReal • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨hVAux, hIndepAux7⟩ := nondegenerate_indep_integer_shift hX hi (factors_through_self V)
  have hReductionDeterminedByV : determinedBy (project2 (p ^ n) V) V := by prove_determined_by
  obtain ⟨L, hNondegenerate9, hCouplingIndep, hErrLe12⟩ := exists_indep_coupling_le_error hIndepAux7.symm hReductionDeterminedByV hNondegL
  obtain ⟨E, Q, hENondegenerate, hIndepEQ, pS⟩ := exists_splitting_of_ker_le_range hle hVAux hCouplingIndep.symm
  have hIndepEQV : Indep (pair2 E Q) V := hIndepEQ.mono (factors_through_self _) (snd_factors_through_pair L V)
  have hNondegE6 := (nondegenerate_pair_iff.1 hENondegenerate).1
  obtain ⟨hSubNondegenerate, -⟩ := nondegenerate_indep_sub hNondegE6 (hIndepEQV.mono (fst_factors_through_pair E Q) (factors_through_self V)) hReductionDeterminedByV
  obtain ⟨uD, -⟩ := nondegenerate_indep_sub hNondegE6 (hIndepEQ.mono (fst_factors_through_pair E Q) (fst_factors_through_pair L V)) (factors_through_self L)
  obtain ⟨p₄, h4⟩ := h.exists_rounded_average 3; obtain ⟨p₅, h5⟩ := h.exists_rounded_average 4
  have hIndexJ := h.two_le_J; have hl := h.log_card_prime_power_le_J
  have hLiftErrorLe : prob (fun ω => lift2 (shift2 X' V) ω ≠ lift2 E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact hPowLe23)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - project2 (p ^ n) V ω, ⟨hSubNondegenerate, (event_measure_le_add_of_imp_or hLiftErrorLe ((shift_wraparound_prob_le hX hi hm).trans hRatioLe9)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun otherLevel hOtherLevel => ?_⟩
  · have e : lift2 E ω = lift2 X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((lift2 X' ω : ℤ) : ZMod (p ^ n))
    rw [← integer_lift_cast_eq E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := eqv_smul (T.q_equivariant j hj).eqv ρ
  have hScaledPartitionEQ : Invariant2 (pair2 E Q) (s.lambdaNNReal • partitionValue W (pair2 E Q)) := fixed_smul (partitionElement_fixedByStabilizer hENondegenerate.1) _
  have weightedDirectionalDerivative : determinedBy (fun ω => E ω - L ω) (pair2 (pair2 E Q) L) := by prove_determined_by
  have f₀ : determinedBy (fun ω => E ω - project2 (p ^ n) V ω) (pair2 (pair2 E Q) (project2 (p ^ n) V)) := by prove_determined_by
  have hEquivAux2 := fixed_box (fixed_smul_of_determined_by (T.q_equivariant j hj).eqv uD weightedDirectionalDerivative ρ) (hScaledPartitionEQ.mono (fst_factors_through_pair _ L))
  have hEquivAux := fixed_box (fixed_smul_of_determined_by (T.q_equivariant j hj).eqv hSubNondegenerate f₀ ρ)
    (hScaledPartitionEQ.mono (fst_factors_through_pair _ (project2 (p ^ n) V)))
  have hPairLV : determinedBy (project2 (p ^ n) V) (pair2 L V) := by prove_determined_by
  have d₂ : dist (stabilizerProj V (ρ • T.q j (fun ω => E ω - project2 (p ^ n) V ω) ⊞₂ s.lambdaNNReal • partitionValue W (pair2 E Q)))
      (meet2 W s.lambdaNNReal (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * upperScaleNN s.etaOfScale s.lam * ackermannBound2 s) := by
    rw [← stabilizer_proj_sub_box_add_partition hy s.lambdaNNReal hENondegenerate hNondegenerate9 (hIndepEQ.mono (factors_through_self _) (fst_factors_through_pair L V)), stabilizer_proj_eq_of_indep hIndepEQV hReductionDeterminedByV hEquivAux,
      ← stabilizer_proj_eq_of_indep hIndepEQ hPairLV hEquivAux, ← stabilizer_proj_eq_of_indep hIndepEQ (fst_factors_through_pair L V) hEquivAux2]
    refine (dist_proj_le2 _ _ _).trans ((dist_box_le_right _ _ _).trans_eq (MetricCone.dist_smul_smul _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (controlled_approx_of_same_point hIndexJ hl (T.q_equivariant j hj).eqv (app_le_app_iff.1 (T.q_le_integrated_column_dimension j hj)) hSubNondegenerate uD ?_) ρ.2))
    exact (prob_mono fun ω hA hB => hA (by rw [hB])).trans (hErrLe12.trans (by linarith))
  have d₃ : dist (meet2 W s.lambdaNNReal (fun E' => ρ • T.q j E') L) (s.lambdaNNReal • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.scaled_q_bounds j hj ρ hρ L hNondegenerate9).2)
  have hMismatchL : prob (fun ω => L ω ≠ otherLevel ω) ≤ s.J⁻¹ ^ 3 := (event_measure_le_add_of_imp_or hErrLe12 hOtherLevel.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have hNextLevelLe := (MetricCone.dist_smul_smul s.lambdaNNReal (T.G (j + 1) L) (T.G (j + 1) otherLevel)).trans_le
    (mul_le_mul_of_nonneg_left
      (controlled_approx_of_same_point hIndexJ hl (T.up_symmetric (j + 1) hj).eqv (approx_le_zero_of_le_partition (T.generator_mono (j + 1) hj)) hNondegenerate9 hOtherLevel.1 hMismatchL) s.lambdaNNReal.2)
  have hComparisonAux := dist_partition_pair_le_of_lift_error (W := W) h hq hVAux.1 hENondegenerate.1 (hLiftErrorLe.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.logEventually, h.t_lower_bound]
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.t_lower_bound; unfold Sc.t at ht
  have he : s.etaOfScale ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (upperScaleNN s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
    rw [upperScaleNN, Real.coe_toNNReal', AuxiliaryTheory.PrimeCoordinates.upperWindow]; exact max_le (by nlinarith) (by linarith)
  have k₀ := ackermann_bound_nonneg s
  have B : s.lam * ackermannBound2 s ≤ 32⁻¹ := by nlinarith [h.hLamAck, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * upperScaleNN s.etaOfScale s.lam * ackermannBound2 s ≤ s.lam * (2 * s.lam) * ackermannBound2 s :=
    mul_le_mul_of_nonneg_right (mul_le_mul hRhoLeLam hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_proj_le2 V _ _).trans ((dist_box_le_left _ _ _).trans_eq
      (MetricCone.dist_smul_smul _ _ _))) d₂) d₃)) hNextLevelLe)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left hComparisonAux (by linarith : (0 : ℝ) ≤ s.lam)
  rw [hLamCoeEq, NNReal.coe_one]
  linarith [h.hLamAck]

theorem exists_pair_stabilizer_proj_dist_le {x x' : (SampleDomain → ZMod (p ^ n)) → W.M.F} {X Y : SampleDomain → ℤ} {Q : ℤ} {E' L₀ : SampleDomain → ZMod (p ^ n)}
    (hx : EquivariantPolarFamily x) (hx' : EquivariantPolarFamily x') (le : Le x (partitionValue W)) (hNondegL : Uniform2 L₀)
    (hLZeroIndep : prob (fun ω => L₀ ω ≠ project2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (hEPrimeNondegenerate : Uniform2 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hFourMulAddLe : prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * ackermannBound2 s := by
  obtain ⟨p₄, h4⟩ := h.exists_rounded_average 3; obtain ⟨p₅, h5⟩ := h.exists_rounded_average 4
  have hIndexJ := h.two_le_J; have hl := h.log_card_prime_power_le_J
  have hSumReductionDetermined : determinedBy (project2 (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by prove_determined_by
  obtain ⟨L, hNondegenerate9, hIndepL, hErrLe12⟩ := exists_indep_coupling_le_error hi.symm hSumReductionDetermined hNondegL
  obtain ⟨hSubNondegenerate2, hSubIndep⟩ := nondegenerate_indep_sub hNondegenerate9 (hIndepL.mono (fst_factors_through_pair _ _) (factors_through_self _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by prove_determined_by)
  have hCouplingErrorLe := hErrLe12.trans hLZeroIndep
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', nondegenerate_pair_linear_forms hSubNondegenerate2 hEPrimeNondegenerate hSubIndep,
    (event_measure_le_add_of_imp_or hCouplingErrorLe hFourMulAddLe fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [project2, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have hLinearComboEqL : linearCombo (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [linearCombo]; ring
  rw [hLinearComboEqL, box_comm, proj_box_eq_of_indep hIndepL.symm (snd_factors_through_pair L _) (hx'.outputNode E' hEPrimeNondegenerate) (hx'.eqv.perm_apply_eq_of_fixes_torsion hEPrimeNondegenerate)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9).mono (fst_factors_through_pair L _))]
  have d₁ := dist_stabilizer_proj_of_approx hIndexJ hl hx.eqv (approx_le_zero_of_le_partition le) hNondegenerate9 hi.2.1 hSumReductionDetermined hCouplingErrorLe (by linarith)
  have d₂ := controlled_approx_of_same_point hIndexJ hl hx.eqv (approx_le_zero_of_le_partition le) hNondegenerate9 hE.1 ((event_measure_le_add_of_imp_or hCouplingErrorLe hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (stabilizerProj (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
