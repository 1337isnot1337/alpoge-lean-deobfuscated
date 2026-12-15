/- Reading edition
For a term model over residues mod pⁿ, proves nondegeneracy and independence of low
digits, Gram identities equal to profile mass, lower bounds for paired cones and shift
invariance of digit sums.
-/

module
public import P.AuxiliaryBounds.T.TopDigitShearMidpointConstruction
public import P.AuxiliaryBounds.L.LayeredDigitSumNormBounds
public import P.AuxiliaryBounds.D.DigitLiftDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

namespace ShearLiftData

variable {n : ℕ} {v : ℤ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {I₀ : Finset CoordSlot} {L L' : SampleDomain → ℤ} {η : ℝ}

open DigitLifting2

omit [W.IsDense] in
private theorem nondegenerate_and_indep_lowDigit (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) :
    Uniform2 (fun o => (((approxData3.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((approxData3.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (secondCoord o, topDigit p n (approxData3.E₁ o), approxData3.R o, approxData3.R' o)) := by
  have hU : Uniform2 (pair2 approxData3.E₁ fun o => (approxData3.E₂ o, approxData3.R o, approxData3.R' o)) := approxData3.exists_uniform_multiplier_of_lifts
  obtain ⟨hNondeg38, -, hind⟩ := nondegenerate_pair_iff.1 hU
  have hEOnePairNondeg : Uniform2 (pair2 (fun o => (((approxData3.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => topDigit p n (approxData3.E₁ o)) :=
    Locality.nondegenerate_comp_equiv hNondeg38 (zmodSuccEquiv p n)
  obtain ⟨hFirstNondeg3, -, hEOneIndep⟩ := nondegenerate_pair_iff.1 hEOnePairNondeg
  have hY : Indep (fun o => (approxData3.E₂ o, approxData3.R o, approxData3.R' o))
      (pair2 (fun o => (((approxData3.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => topDigit p n (approxData3.E₁ o)) :=
    hind.symm.mono (Locality.factors_through_self _) fun ω ω' h => by simp [pair2, h]
  have h3 := (Indep.box_assoc2 hY hEOneIndep).2
  refine ⟨hFirstNondeg3, h3.mono (Locality.factors_through_self _) fun ω ω' h => ?_⟩
  simp only [pair2, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← approxData3.secondCompat ω, ← approxData3.secondCompat ω', h1]

private theorem gram_shifted_digitSum_eq_mass (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (c : ZMod (p ^ n)) :
    pairing2 (partitionValue W fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)) (layeredDigitSum system n a fun o => firstCoord o + c * secondCoord o) =
      mass2 p n a := by
  obtain ⟨hFirstNondeg3, hI⟩ := nondegenerate_and_indep_lowDigit approxData3
  set Z := fun o => (secondCoord o, topDigit p n (approxData3.E₁ o), approxData3.R o, approxData3.R' o) with hDataZ
  have hShiftLift2 := Indep.shearMatrix hFirstNondeg3 hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((approxData3.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => firstCoord o + c * secondCoord o := by
    funext ω
    simp only [Equiv.coe_addRight, hDataZ, approxData3.firstCompat ω]
    ring
  rw [hL] at hShiftLift2
  have hF : partitionValue W (fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)) =
      partitionValue W (pair2 (fun o => firstCoord o + c * secondCoord o) Z) := by
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      simp only [pair2, hDataZ, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : firstCoord ω = firstCoord ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((approxData3.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((approxData3.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [approxData3.firstCompat, approxData3.firstCompat, e1, h2]
      simp only [eq_of_reduction_and_top_digit_eq e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : firstCoord ω = firstCoord ω' := by
        have a1 := approxData3.firstCompat ω
        have a2 := approxData3.firstCompat ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [pair2, hDataZ, e1, h1, h2, h3, h4]
  rw [hF]
  exact gram_indep_pair_layered_sum_eq_mass system ha hShiftLift2.1 hShiftLift2.2

private theorem gram_digitSum_aux_eq_mass (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord))
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) :
    pairing2 (partitionValue W fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)) (layeredDigitSum system n a secondCoord) = mass2 p n a := by
  have hU : Uniform2 (pair2 approxData3.E₁ (pair2 approxData3.E₂ fun o => (approxData3.R o, approxData3.R' o))) := approxData3.exists_uniform_multiplier_of_lifts
  obtain ⟨-, hY, hind⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨-, -, h2⟩ := nondegenerate_pair_iff.1 hY
  have hI : Indep secondCoord (pair2 approxData3.E₁ fun o => (approxData3.R o, approxData3.R' o)) :=
    (Indep.box_assoc2 hind h2).2.mono (fun ω ω' h => by rw [← approxData3.secondCompat ω, ← approxData3.secondCompat ω', h])
      (Locality.factors_through_self _)
  have hF : partitionValue W (fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)) =
      partitionValue W (pair2 secondCoord (pair2 approxData3.E₁ fun o => (approxData3.R o, approxData3.R' o))) := by
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [pair2, h]
  rw [hF]
  exact gram_indep_pair_layered_sum_eq_mass system ha (nondegenerate_pair_iff.1 hCoordPairNondeg).2.1 hI

theorem cone_split_eq (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e levelParam2 k i₀ n om) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) :
    (layeredDigitSum system n (scaleProfile t lam e om n) (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂
        layeredDigitSum system n (lowerStageProfile t lam e om n) secondCoord) ⊞₂ partitionValue W approxData3.residueWithLabel = approxData3.stageCone system t lam e om ∧
      (layeredDigitSum system n (scaleProfile t lam e om n) (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂
        layeredDigitSum system n (lowerStageProfile t lam e om n) secondCoord) ⊞₂ partitionValue W approxData3.rightTopDigitPair = approxData3.rightLiftedProfileSum system t lam e om := by
  obtain ⟨-, -, hParameterAux, haS⟩ := second_profiles_decreasing h
  have hpos : ∀ μ ∈ admissibleInterval p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.hNBound5
    have h2 : 0 < 1 / (2 * e) := by
      have := h.tPowInvPos
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hOneLeWeight : ∀ i ≤ n, ∀ μ ∈ admissibleInterval p, 1 ≤ upperStageProfile t lam e om n i μ := fun i hi μ hμ => by
    have hc := (int_step_coe_eqs h (hpos μ hμ) i).2.2.2 hi
    have hy := profile_hypothesis_holds h (hpos μ hμ)
    have hq := (ExceptionRate.cumulative_bounds_and_interlacing hy i).1
    have hω := hy.nonneg5 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [ExceptionRate.a']
    linarith
  have han : ∀ μ ∈ admissibleInterval p, upperStageProfile t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (int_step_coe_eqs h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := profile_hypothesis_holds h (hpos μ hμ)
    have hT := (ExceptionRate.T_antitone_and_eventually_zero hy).2 n (Nat.sub_le n 1)
    have hk : ExceptionRate.cappedThreshold e (tShift t μ) (lamShift lam μ) (realProfile om μ) n = 0 := by
      unfold ExceptionRate.cappedThreshold
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.pos_twisted.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [ExceptionRate.a', ExceptionRate.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.zero_of_ge n hi₀]
    norm_num
  have hTermPairNondeg : Uniform2 (pair2 approxData3.E₁ (pair2 approxData3.E₂ fun o => (approxData3.R o, approxData3.R' o))) := approxData3.exists_uniform_multiplier_of_lifts
  obtain ⟨hNondeg38, hY, -⟩ := nondegenerate_pair_iff.1 hTermPairNondeg
  obtain ⟨hEOneNondeg, -, -⟩ := nondegenerate_pair_iff.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := nondegenerate_shear3 approxData3.nondegenerate_top_digit_pairs.1 (v : ZMod (p ^ n))
    exact digit_sum_lift_eq system hW haS hParameterAux hOneLeWeight han hNondeg38 hEOneNondeg approxData3.firstCompat approxData3.secondCompat hU
  · have hU := nondegenerate_shear3 approxData3.nondegenerate_top_digit_pairs.2 ((v + p : ℤ) : ZMod (p ^ n))
    have hShiftLift2 := Uniform2.shearMatrix hTermPairNondeg fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : Uniform2 fun o => approxData3.E₁ o + (p : ZMod (p ^ (n + 1))) * approxData3.E₂ o := by
      have := (nondegenerate_pair_iff.1 hShiftLift2).1
      simpa only [pair2, Equiv.coe_addRight] using this
    have hr : ∀ o, (((approxData3.E₁ o + (p : ZMod (p ^ (n + 1))) * approxData3.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, approxData3.firstCompat, approxData3.secondCompat]
      push_cast
      ring
    exact digit_sum_lift_eq system hW haS hParameterAux hOneLeWeight han hF hEOneNondeg hr approxData3.secondCompat hU


theorem mass_sum_le_gram_pairedCone (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e levelParam2 k i₀ n om) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : levelParam2 ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n) - 6 * η * M ^ 2 ≤
      pairing2 (partitionValue W (restrictTo I₀)) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') := by
  obtain ⟨hpS, hSecondFamily, -, -⟩ := first_profiles_decreasing h
  set X := fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o) with hX
  set y := pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s' with hy
  have hPartitionGramAux := inner_box_left_of_compatible (partitionValue W X) (layeredDigitSum system n (pS t lam e om n) (projectiveForm firstCoord secondCoord s'))
    (layeredDigitSum system n (qStep t lam e om n) (projectiveCompanion firstCoord secondCoord s'))
  have hA : pairing2 (partitionValue W X) (layeredDigitSum system n (pS t lam e om n) (projectiveForm firstCoord secondCoord s')) = mass2 p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact gram_digitSum_aux_eq_mass system approxData3 hCoordPairNondeg hpS
    · exact gram_shifted_digitSum_eq_mass system approxData3 hpS _
  have hB : pairing2 (partitionValue W X) (layeredDigitSum system n (qStep t lam e om n) (projectiveCompanion firstCoord secondCoord s')) = mass2 p n (qStep t lam e om n) := by
    rcases s' with _ | s
    · have e0 : firstCoord = fun o => firstCoord o + (0 : ZMod (p ^ n)) * secondCoord o := by
        funext o
        simp
      show pairing2 (partitionValue W X) (layeredDigitSum system n (qStep t lam e om n) firstCoord) = _
      have h0 := gram_shifted_digitSum_eq_mass system approxData3 hSecondFamily 0
      rw [← e0] at h0
      exact h0
    · exact gram_digitSum_aux_eq_mass system approxData3 hCoordPairNondeg hSecondFamily
  have hSumLeGram : mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n) ≤ pairing2 (partitionValue W X) y := by
    rw [← hA, ← hB]
    exact hPartitionGramAux
  have hBothLeFourM : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (qStep t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := profiles_le_add h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : norm2 y ≤ 6 * M ^ 2 :=
    norm_layeredSum_pair_le system hW hM hn hnp hpS hSecondFamily (fun i μ => (hBothLeFourM i μ).1) (fun i μ => (hBothLeFourM i μ).2)
      (nondegenerate_shear (p := p) hCoordPairNondeg s').1
  have hd : dist (partitionValue W X) (partitionValue W (restrictTo I₀)) ≤ η := by
    rw [dist_comm]
    exact approxData3.hAdditionalBound2
  have hab := abs_inner_sub_le_norm_mul_dist y (partitionValue W X) (partitionValue W (restrictTo I₀))
  rw [inner_comm y, inner_comm y] at hab
  have hNormMulDistLe : norm2 y * dist (partitionValue W X) (partitionValue W (restrictTo I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [hNormMulDistLe, this, hSumLeGram]

theorem norm_term_le_base_add (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) :
    norm2 (partitionValue W approxData3.residueWithLabel) ≤ norm2 (partitionValue W (restrictTo I₀)) + η ∧ norm2 (partitionValue W approxData3.rightTopDigitPair) ≤ norm2 (partitionValue W (restrictTo I₀)) + η := by
  set X : SampleDomain → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × approxData3.ρ × approxData3.ρ := fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)
    with hXDef5
  have hX : Loc X := by
    refine Loc.of_determined approxData3.exists_uniform_multiplier_of_lifts.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [hXDef5, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← approxData3.secondCompat ω, ← approxData3.secondCompat ω', h2]
  have hp2 : ∀ ω ω', secondCoord ω = secondCoord ω' →
      (p : ZMod (p ^ (n + 1))) * approxData3.E₂ ω = (p : ZMod (p ^ (n + 1))) * approxData3.E₂ ω' := by
    intro ω ω' h
    rw [← approxData3.secondCompat ω, ← approxData3.secondCompat ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (approxData3.E₂ ω), ← ZMod.natCast_zmod_val (approxData3.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : SampleDomain → Δ), determinedBy Z X → norm2 (partitionValue W Z) ≤ norm2 (partitionValue W (restrictTo I₀)) + η := by
    intro Δ Z hDataZ
    have hLocZ : Loc Z := Loc.of_determined hX hDataZ
    have h1 : norm2 (partitionValue W Z) ≤ norm2 (partitionValue W X) := by
      have hsq : norm2 (partitionValue W Z) ^ 2 ≤ norm2 (partitionValue W X) ^ 2 := by
        rw [normFromZero_partitionElement_sq hLocZ, normFromZero_partitionElement_sq hX]
        exact entropy_le_of_measurable hX hDataZ
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : norm2 (partitionValue W X) ≤ norm2 (partitionValue W (restrictTo I₀)) + η := by
      have ht := dist_triangle (partitionValue W X) (partitionValue W (restrictTo I₀)) 0
      have hn : dist (partitionValue W X) (partitionValue W (restrictTo I₀)) ≤ η := by
        rw [dist_comm]
        exact approxData3.hAdditionalBound2
      unfold norm2
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [hXDef5, Prod.mk.injEq] at h
    simp only [ShearLiftData.residueWithLabel, h.1, h.2.2.1]
  · simp only [hXDef5, Prod.mk.injEq] at h
    simp only [ShearLiftData.rightTopDigitPair, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end ShearLiftData

theorem relation_of_integer_shift {n : ℕ} (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (v : ℤ) :
    IsAdaptedProjectiveBasis firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) secondCoord := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [ratio_scalar_descends, Fin.sum_univ_two]
  · funext ω
    simp [ratio_scalar_descends, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, projectiveForm]
    simp only [slotCompression, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem digitSum_shift_boxAdd_eq {n : ℕ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {om : ℕ → ℝ → ℝ≥0}
    (hom : IsDecreasingProfile n om) (v : ℤ) :
    layeredDigitSum system n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord =
      layeredDigitSum system n om firstCoord ⊞₂ layeredDigitSum system n om secondCoord := by
  have hs := layeredDigitSum_shear_invariant system hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) hCoordPairNondeg
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * firstCoord ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * secondCoord ω) =
      fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end ZeroEstimates
