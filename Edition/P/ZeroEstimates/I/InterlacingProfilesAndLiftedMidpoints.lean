/- Reading edition
Establishes half-unit corrections and interlacing inequalities for lifted profiles, then
rewrites a midpoint using a lower-level cone expression and a scaled partition element.
-/

module
public import P.ZeroEstimates.M.MeasurableStageSequenceBounds
public import P.ZeroEstimates.A.AdjustedProfileInterlacingAndGap
public import P.ZeroEstimates.S.ShearedPairMidpointsAndDigitLifting
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.P.PartitionDistancesForModularPairData
public import P.ZeroEstimates.U.UniformStabilizerProjectionCloseness
public import P.ZeroEstimates.A.ApproximateStabilizerFixityAndCancellation
public import P.ZeroEstimates.S.StageSequenceInterlacing
public import P.ZeroEstimates.P.ProfileGramAndDistanceIdentities
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Nondegeneracy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} {n : ℕ}

theorem lower_mid_eq_shifted_half_add_half (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : WeightParameters.ProfileHypotheses t lam e levelParam2 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ admissibleWindow p) :
    Cone.lowerMidProfile (WeightParameters.upperStageProfile t lam e om n) (WeightParameters.lowerStageProfile t lam e om n) i μ =
      (WeightParameters.shiftedHalfA t lam e om n + (1 / 2 : ℝ≥0) • Cone.prefixProfile (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := WeightParameters.profile_hypothesis_holds h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := WeightParameters.int_step_coe_eqs h hμ0 0
    simp only [Cone.lowerMidProfile, Pi.add_apply, Pi.smul_apply, Cone.prefixProfile, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [ExceptionRate.upperProfile2]
  · obtain ⟨-, -, h3, h4⟩ := WeightParameters.int_step_coe_eqs h hμ0 (m + 1)
    obtain ⟨-, -, hLevel14, -⟩ := WeightParameters.int_step_coe_eqs h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.lowerMidProfile, Pi.add_apply, Pi.smul_apply, Cone.prefixProfile, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (hLevel14 hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [ExceptionRate.upperProfile2, ExceptionRate.mean2]
    · have hm : m < n := by omega
      have hx := ExceptionRate.upper_profile_at_n_eq_half hy
      have hu : WeightParameters.shiftedHalfA t lam e om n (m + 1) μ = 0 := by
        simp [WeightParameters.shiftedHalfA, WeightParameters.intStep, hμ0, heq]
      simp only [Cone.lowerMidProfile, Pi.add_apply, Pi.smul_apply, Cone.prefixProfile, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (hLevel14 hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : ExceptionRate.upperProfile2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [ExceptionRate.upperProfile2, ExceptionRate.mean2] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : WeightParameters.upperStageProfile t lam e om n (m + 1) μ = 0 := by
        simp [WeightParameters.upperStageProfile, WeightParameters.intStep, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : WeightParameters.shiftedHalfA t lam e om n (m + 1) μ = 0 := by
        simp [WeightParameters.shiftedHalfA, WeightParameters.intStep, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.lowerMidProfile, Cone.prefixProfile, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem upper_mid_eq_shifted_half_add_half (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : WeightParameters.ProfileHypotheses t lam e levelParam2 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ admissibleWindow p) :
    Cone.upperMidProfile (WeightParameters.upperStageProfile t lam e om n) (WeightParameters.lowerStageProfile t lam e om n) i μ =
      (WeightParameters.shiftedHalfB t lam e om n + (1 / 2 : ℝ≥0) • Cone.prefixProfile n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | hSumLe23
  · obtain ⟨-, -, h3, -⟩ := WeightParameters.int_step_coe_eqs h hμ0 i
    obtain ⟨-, -, -, h4⟩ := WeightParameters.int_step_coe_eqs h hμ0 (i + 1)
    simp only [Cone.upperMidProfile, Pi.add_apply, Pi.smul_apply, Cone.prefixProfile, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [ExceptionRate.lowerProfile, ExceptionRate.mean2]
  · have ha : WeightParameters.upperStageProfile t lam e om n (i + 1) μ = 0 := by
      simp [WeightParameters.upperStageProfile, WeightParameters.intStep, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : WeightParameters.lowerStageProfile t lam e om n i μ = 0 := by
      simp [WeightParameters.lowerStageProfile, WeightParameters.intStep, hμ0, show ¬ i < n by omega]
    have hu : WeightParameters.shiftedHalfB t lam e om n i μ = 0 := by
      simp [WeightParameters.shiftedHalfB, WeightParameters.intStep, hμ0, show ¬ i < n by omega]
    simp [Cone.upperMidProfile, Cone.prefixProfile, ha, hc, hu, show ¬ i < n by omega]

theorem decreasing_profile_succ {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) : IsDecreasingProfile (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem isDecreasingProfile_cone {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile m a) (t : ℝ≥0) : IsDecreasingProfile m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem norm_character_term_le {m j : ℕ} (hj : j ≤ m) : IsDecreasingProfile m (Cone.prefixProfile j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.prefixProfile]; split_ifs <;> exact measurable_const
  · simp only [Cone.prefixProfile]; split_ifs <;> simp
  · simp only [Cone.prefixProfile]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.prefixProfile, show ¬ i < j by omega]

theorem shifted_halves_interlace (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : WeightParameters.ProfileHypotheses t lam e levelParam2 k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ admissibleWindow p) :
    WeightParameters.shiftedHalfB t lam e om n m μ ≤ WeightParameters.shiftedHalfA t lam e om n m μ ∧
      WeightParameters.shiftedHalfA t lam e om n (m + 1) μ ≤ WeightParameters.shiftedHalfB t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := WeightParameters.profile_hypothesis_holds h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := WeightParameters.int_step_coe_eqs h hμ0 m
    have hpi := ExceptionRate.profile_half_bounds_and_interlacing hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, hLevel14, -⟩ := WeightParameters.int_step_coe_eqs h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (hLevel14 hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : WeightParameters.shiftedHalfA t lam e om n (m + 1) μ = 0 := by
          simp [WeightParameters.shiftedHalfA, WeightParameters.intStep, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → WeightParameters.shiftedHalfA t lam e om n j μ = 0 := fun j hj => by
      simp [WeightParameters.shiftedHalfA, WeightParameters.intStep, hμ0, show ¬ j < n by omega]
    have hCoeffZero : WeightParameters.shiftedHalfB t lam e om n m μ = 0 := by
      simp [WeightParameters.shiftedHalfB, WeightParameters.intStep, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), hCoeffZero]; exact ⟨le_rfl, le_rfl⟩

theorem mid_eq_half_smul_box_sum [Fact p.Prime] {W : ResidueClosureModel p} (x y : W.M.F) : CompleteCATZeroSpace.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open WeightParameters in
theorem lifted_midpoint_sum_decomposition [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e levelParam2 k i₀ n om) {v : ℤ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}
    (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))}
    {R R' : SampleDomain → ρ} (hu : Uniform2 fun o => (E₁ o, E₂ o, R o, R' o))
    (firstCompat : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = firstCoord o + (v : ZMod (p ^ n)) * secondCoord o)
    (secondCompat : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = secondCoord o) :
    CompleteCATZeroSpace.mid ((layeredDigitSum S (n + 1) (upperStageProfile t lam e om n) E₁ ⊞₂ layeredDigitSum S (n + 1) (lowerStageProfile t lam e om n) E₂) ⊞₂ partitionValue W R)
        ((layeredDigitSum S (n + 1) (upperStageProfile t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          layeredDigitSum S (n + 1) (lowerStageProfile t lam e om n) E₂) ⊞₂ partitionValue W R') =
      Cone.pairedCone S n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • partitionValue W (fun o => (E₁ o, secondCoord o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := second_profiles_decreasing h
  have hn : n ≠ 0 := by
    have h1 := h.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have hNondegNestedPair : Uniform2 (pair2 E₁ (pair2 E₂ (pair2 R R'))) := hu
  obtain ⟨hNondegEOne, hNondegRest, hi1⟩ := nondegenerate_pair_iff.1 hNondegNestedPair
  obtain ⟨hNondegETwo, hNondegRPair, hIndepETwoRPair⟩ := nondegenerate_pair_iff.1 hNondegRest
  obtain ⟨hR, hR', hIndepRRPrime⟩ := nondegenerate_pair_iff.1 hNondegRPair
  have hNondegPairQuad : Uniform2 (pair2 (pair2 E₁ E₂) (pair2 R R')) := by
    have := hNondegNestedPair.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨hNondegEPair, -, hIndepEPairRPair⟩ := nondegenerate_pair_iff.1 hNondegPairQuad
  have hi12 : Indep E₁ E₂ := (nondegenerate_pair_iff.1 hNondegEPair).2.2
  obtain ⟨hNondegShift, hIndepShiftETwo⟩ := TowerApproximation.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) hNondegEOne hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : Uniform2 fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := hNondegEPair.comp (uniform_fibers_equiv (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, hFlat, hmem, hN, -⟩ := S.exists_common_flat_orthogonal_cone (E := ![E₁, E₂]) hF
  have hFamilyDeterminedByEPair : determinedBy (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (pair2 E₁ E₂) := by
    intro ω ω' hω
    simp only [pair2, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have hPolarAndFixed : ∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (pair2 E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono hFamilyDeterminedByEPair⟩
  have m1 : ∀ s, IsDecreasingProfile (n + 1) s → layeredDigitSum S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.layered_digit_sum_mem_cone S hs)
  have hETwoMem : ∀ s, IsDecreasingProfile (n + 1) s → layeredDigitSum S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.layered_digit_sum_mem_cone S hs)
  have hf1 : determinedBy E₁ (pair2 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : determinedBy E₂ (pair2 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : determinedBy (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (pair2 E₁ E₂) :=
    fun ω ω' hω => by
      simp only [pair2, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : determinedBy R (pair2 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hRPrimeDeterminedByRPair : determinedBy R' (pair2 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := decreasing_profile_succ hc
  have hX1 := decreasing_profile_succ hX
  have hYDerived := decreasing_profile_succ hY
  have hB1 : IsDecreasingProfile (n + 1) (Cone.prefixProfile (n + 1) 1) :=
    norm_character_term_le le_rfl
  have hBaseAtN : IsDecreasingProfile (n + 1) (Cone.prefixProfile n 1) :=
    norm_character_term_le n.le_succ
  set a := upperStageProfile t lam e om n with hAEq6
  set c := lowerStageProfile t lam e om n with hcEq8
  set shiftedE : SampleDomain → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with hLiftedDef
  set A := layeredDigitSum S (n + 1) a E₁ with hADef2
  set C := layeredDigitSum S (n + 1) c E₂ with hCDef
  set A' := layeredDigitSum S (n + 1) a shiftedE with hAPrimeDef
  have hEOnePolarFixed := (S.generator_cone_flat_polar_fixed hNondegEOne).2 _ (Cone.layered_digit_sum_mem_cone S (E := E₁) ha)
  have hETwoPolarFixed := (S.generator_cone_flat_polar_fixed hNondegETwo).2 _ (Cone.layered_digit_sum_mem_cone S (E := E₂) hc1)
  have hShiftPolarFixed := (S.generator_cone_flat_polar_fixed hNondegShift).2 _ (Cone.layered_digit_sum_mem_cone S (E := shiftedE) ha)
  have hConeCombination := Cone.mid_eq_mid_profiles_succ S ha hc hNondegEPair 1 1
  have hUnitCombinationEq : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = shiftedE := by
    funext ω; simp [hLiftedDef]
  rw [hUnitCombinationEq] at hConeCombination
  set X := A ⊞₂ C with hXDef2
  set X' := A' ⊞₂ C with hXPrimeDef
  have hEOneBoxDecomp : layeredDigitSum S (n + 1) (Cone.lowerMidProfile a c) E₁ =
      layeredDigitSum S (n + 1) (shiftedHalfA t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • layeredDigitSum S (n + 1) (Cone.prefixProfile (n + 1) 1) E₁ := by
    rw [Cone.layered_digit_sum_congr_on_window S (fun i μ hμ => lower_mid_eq_shifted_half_add_half hW h i μ hμ), Cone.weighted_sum_add S hX1 (isDecreasingProfile_cone hB1 _) hNondegEOne,
      Cone.layeredDigitSum_smul S hB1 _ hNondegEOne]
  have hETwoBoxDecomp : layeredDigitSum S (n + 1) (Cone.upperMidProfile a c) E₂ =
      layeredDigitSum S (n + 1) (shiftedHalfB t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • layeredDigitSum S (n + 1) (Cone.prefixProfile n 1) E₂ := by
    rw [Cone.layered_digit_sum_congr_on_window S (fun i μ hμ => upper_mid_eq_shifted_half_add_half hW h i μ hμ), Cone.weighted_sum_add S hYDerived (isDecreasingProfile_cone hBaseAtN _) hNondegETwo,
      Cone.layeredDigitSum_smul S hBaseAtN _ hNondegETwo]
  set xOne := layeredDigitSum S (n + 1) (shiftedHalfA t lam e om n) E₁ with hEqX
  set xTwo := layeredDigitSum S (n + 1) (shiftedHalfB t lam e om n) E₂ with hEqY2
  set B₁ := layeredDigitSum S (n + 1) (Cone.prefixProfile (n + 1) 1) E₁ with hFirstDef2
  set B₂ := layeredDigitSum S (n + 1) (Cone.prefixProfile n 1) E₂ with hSecondDef2
  have hXOneMem := m1 _ hX1
  have hXTwoMem := hETwoMem _ hYDerived
  have hHalfBOneMem := hFlat.smul (1 / 2) _ (m1 _ hB1)
  have hHalfBTwoMem := hFlat.smul (1 / 2) _ (hETwoMem _ hBaseAtN)
  have hCombinedBoxMem : (xOne ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (xTwo ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    hFlat.box _ (hFlat.box _ hXOneMem _ hHalfBOneMem) _ (hFlat.box _ hXTwoMem _ hHalfBTwoMem)
  have hPartitionRFixed : Invariant2 (pair2 R R') (partitionValue W R) := (partitionElement_fixedByStabilizer hR.1).mono hfR
  have hPartitionRPrimeFixed : Invariant2 (pair2 R R') (partitionValue W R') := (partitionElement_fixedByStabilizer hR'.1).mono hRPrimeDeterminedByRPair
  have hStabilizerClosure := fun {Γ : Type} (Z : SampleDomain → Γ) => (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have hXInFixedPolar : InFixedPolar X := (invariantPart_and_polar_box_of_indep hi12 hEOnePolarFixed.1 hEOnePolarFixed.2 hETwoPolarFixed.2).2 hETwoPolarFixed.1
  have hXPrimeInFixedPolar : InFixedPolar X' := (invariantPart_and_polar_box_of_indep hIndepShiftETwo hShiftPolarFixed.1 hShiftPolarFixed.2 hETwoPolarFixed.2).2 hETwoPolarFixed.1
  have hXFixedByEPair : Invariant2 (pair2 E₁ E₂) X := (hStabilizerClosure _).box _ (hEOnePolarFixed.2.mono hf1) _ (hETwoPolarFixed.2.mono hf2)
  have hXPrimeFixedByEPair : Invariant2 (pair2 E₁ E₂) X' := (hStabilizerClosure _).box _ (hShiftPolarFixed.2.mono hfp) _ (hETwoPolarFixed.2.mono hf2)
  have hBoxInFixedPolar : InFixedPolar (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • CompleteCATZeroSpace.mid X X' := rfl
    rw [e2, hConeCombination, hEOneBoxDecomp, hETwoBoxDecomp]
    exact (hN _ hCombinedBoxMem).1.smul 2
  have hIndepProductFormula := (indep_product_formulas hIndepEPairRPair hXInFixedPolar hXPrimeInFixedPolar hBoxInFixedPolar hXFixedByEPair hXPrimeFixedByEPair hPartitionRFixed hPartitionRPrimeFixed).2.2
  have hL : CompleteCATZeroSpace.mid ((layeredDigitSum S (n + 1) (upperStageProfile t lam e om n) E₁ ⊞₂ layeredDigitSum S (n + 1) (lowerStageProfile t lam e om n) E₂) ⊞₂ partitionValue W R)
      ((layeredDigitSum S (n + 1) (upperStageProfile t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        layeredDigitSum S (n + 1) (lowerStageProfile t lam e om n) E₂) ⊞₂ partitionValue W R') =
      ((xOne ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (xTwo ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • partitionValue W R ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W R') := by
    show CompleteCATZeroSpace.mid (X ⊞₂ partitionValue W R) (X' ⊞₂ partitionValue W R') = _
    rw [mid_eq_half_smul_box_sum, hIndepProductFormula, smul_box, ← mid_eq_half_smul_box_sum, hConeCombination, hEOneBoxDecomp, hETwoBoxDecomp, smul_box]
  have hEOneReduction : reduce2 p n ∘ E₁ = fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o := funext firstCompat
  have hETwoReduction : reduce2 p n ∘ E₂ = secondCoord := funext secondCompat
  have hEOneReductionSelf : reduce2 p (n + 1) ∘ E₁ = E₁ := by funext o; simp [reduce2]
  have hReducedEOneEq : layeredDigitSum S n (shiftedHalfA t lam e om n) (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) = xOne := by
    rw [← hEOneReduction, hEqX, (Cone.layered_digit_sum_truncate S hX n.le_succ hNondegEOne).2]
  have hReducedETwoEq : layeredDigitSum S n (shiftedHalfB t lam e om n) secondCoord = xTwo := by
    rw [← hETwoReduction, hEqY2, (Cone.layered_digit_sum_truncate S hY n.le_succ hNondegETwo).2]
  have hPartitionEOneEq : partitionValue W E₁ = B₁ := by rw [hFirstDef2, Cone.layered_digit_sum_unit_step S hW le_rfl hNondegEOne, hEOneReductionSelf]
  have hPartitionAuxEq : partitionValue W secondCoord = B₂ := by rw [hSecondDef2, Cone.layered_digit_sum_unit_step S hW n.le_succ hNondegETwo, hETwoReduction]
  have hframe : Cone.IsAdaptedProjectiveBasis firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) secondCoord := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two]
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [slotCompression, pow_zero, Nat.div_one]
      simp only [projectiveForm, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have hConeAtFinitePoint : Cone.pairedCone S n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) =
      xOne ⊞₂ xTwo := by
    rw [Cone.projective_eq_digit_sums_of_frame S hX hY (fun m μ hμ => shifted_halves_interlace hW h m μ hμ) hCoordPairNondeg hframe, hReducedEOneEq, hReducedETwoEq]
  have hAuxRestDetermined : determinedBy (pair2 secondCoord (pair2 R R')) (pair2 E₂ (pair2 R R')) := fun ω ω' hω => by
    simp only [pair2, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← secondCompat, ← secondCompat, hω.1]
  have hIndepEOneAuxRest : Indep E₁ (pair2 secondCoord (pair2 R R')) := hi1.mono (fun ω ω' h => h) hAuxRestDetermined
  have hIndepAuxRPair : Indep secondCoord (pair2 R R') :=
    hIndepETwoRPair.mono (fun ω ω' hω => by rw [← secondCompat, ← secondCompat, hω]) (fun ω ω' h => h)
  have hPartitionQuadDecomp : partitionValue W (fun o => (E₁ o, secondCoord o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (partitionValue W R ⊞₂ partitionValue W R')) := by
    rw [show (fun o => (E₁ o, secondCoord o, R o, R' o)) = pair2 E₁ (pair2 secondCoord (pair2 R R')) from rfl,
      (partitionElement_pair_of_indep hIndepEOneAuxRest).1, (partitionElement_pair_of_indep hIndepAuxRPair).1, (partitionElement_pair_of_indep hIndepRRPrime).1, hPartitionEOneEq, hPartitionAuxEq]
  have hHalfBOneFixed : Invariant2 E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (hStabilizerClosure _).smul _ _ ((S.generator_cone_flat_polar_fixed hNondegEOne).2 _ (Cone.layered_digit_sum_mem_cone S (E := E₁) hB1)).2
  have hHalfBTwoFixedByRest : Invariant2 (pair2 E₂ (pair2 R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((hStabilizerClosure _).smul _ _ ((S.generator_cone_flat_polar_fixed hNondegETwo).2 _ (Cone.layered_digit_sum_mem_cone S (E := E₂) hBaseAtN)).2 : Invariant2 E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • partitionValue W R ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W R' with hGDef
  have hGFixedByRPair : Invariant2 (pair2 R R') G := (hStabilizerClosure _).box _ ((hStabilizerClosure _).smul _ _ hPartitionRFixed) _ ((hStabilizerClosure _).smul _ _ hPartitionRPrimeFixed)
  have hGFixedByRest : Invariant2 (pair2 E₂ (pair2 R R')) G := hGFixedByRPair.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have hIndepBoxResult := (dist_box_and_assoc_of_indep hi1 (hN _ hHalfBOneMem).1 hHalfBOneFixed hHalfBTwoFixedByRest hGFixedByRest).2
  have hHalfPartitionDecomp : (1 / 2 : ℝ≥0) • partitionValue W (fun o => (E₁ o, secondCoord o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [hPartitionQuadDecomp, smul_box, smul_box, smul_box, hIndepBoxResult]
  have hcomm := hFlat.box_box_comm2 hXOneMem hHalfBOneMem hXTwoMem hHalfBTwoMem
  have mU : xOne ⊞₂ xTwo ∈ ℒ := hFlat.box _ hXOneMem _ hXTwoMem
  have hHalfBoxMem : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := hFlat.box _ hHalfBOneMem _ hHalfBTwoMem
  have hfin := (indep_product_formulas hIndepEPairRPair (hPolarAndFixed _ mU).1 (hPolarAndFixed _ hHalfBoxMem).1 (hPolarAndFixed _ (hFlat.box _ mU _ hHalfBoxMem)).1 (hPolarAndFixed _ mU).2
    (hPolarAndFixed _ hHalfBoxMem).2 (hStabilizerClosure _).zero hGFixedByRPair).2.2
  rw [box_zero, zero_box] at hfin
  rw [hL, hcomm, hConeAtFinitePoint, hHalfPartitionDecomp, hfin]


end ZeroEstimates.Nondegeneracy
