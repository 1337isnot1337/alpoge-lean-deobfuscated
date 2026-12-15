/- Reading edition
Defines top-digit extraction and a structure modelling a lift one level higher with two
components and auxiliary labels, then proves the lifted forms match shifted midpoints and
stay close to adapted projections.
-/

module
public import P.ZeroEstimates.P.PartitionDistancesForModularPairData
public import P.ZeroEstimates.U.UniformStabilizerProjectionCloseness
public import P.ZeroEstimates.A.ApproximateStabilizerFixityAndCancellation
public import P.ZeroEstimates.S.StageSequenceInterlacing
public import P.ZeroEstimates.P.ProfileGramAndDistanceIdentities
public import P.ZeroEstimates.S.ShearedPairMidpointsAndDigitLifting
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.P.PrimePowerDigitLayerReduction
public import P.ZeroEstimates.I.InterlacingProfilesAndLiftedMidpoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace Nondegeneracy

variable {p : ℕ} [Fact p.Prime]

def topDigit (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure ShearLiftData (W : ResidueClosureModel p) (n : ℕ) (v : ℤ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (I₀ : Finset CoordSlot)
    (L L' : SampleDomain → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : SampleDomain → ZMod (p ^ (n + 1))
  E₂ : SampleDomain → ZMod (p ^ (n + 1))
  R : SampleDomain → ρ
  R' : SampleDomain → ρ
  exists_uniform_multiplier_of_lifts : Uniform2 fun o => (E₁ o, E₂ o, R o, R' o)
  firstCompat : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = firstCoord o + (v : ZMod (p ^ n)) * secondCoord o
  secondCompat : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = secondCoord o
  baseCongr : determinedBy L (restrictTo I₀)
  shiftedCongr : determinedBy L' (restrictTo I₀)
  controlled_approx_of_same_point : dist (partitionValue W L) (partitionValue W (pair2 E₁ R)) ≤ η
  hApproxBound2 : dist (partitionValue W L') (partitionValue W (pair2 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  hAdditionalBound2 : dist (partitionValue W (restrictTo I₀)) (partitionValue W fun o => (E₁ o, secondCoord o, R o, R' o)) ≤ η

attribute [instance] ShearLiftData.fin ShearLiftData.dec

namespace ShearLiftData

variable {W : ResidueClosureModel p} {n : ℕ} {v : ℤ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {I₀ : Finset CoordSlot} {L L' : SampleDomain → ℤ} {η : ℝ}
  (M : ShearLiftData W n v firstCoord secondCoord I₀ L L' η)

def residueWithLabel : SampleDomain → ZMod p × M.ρ := fun o => (topDigit p n (M.E₁ o), M.R o)

def rightTopDigitPair : SampleDomain → ZMod p × M.ρ :=
  fun o => (topDigit p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem nondegenerate_top_digit_pairs : Uniform2 (fun o => ((firstCoord o, secondCoord o), M.residueWithLabel o)) ∧ Uniform2 (fun o => ((firstCoord o, secondCoord o), M.rightTopDigitPair o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨nondegenerate_unshear_top_digit_pair (v : ZMod (p ^ n)) M.exists_uniform_multiplier_of_lifts M.firstCompat M.secondCompat, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_equiv sh)
  refine nondegenerate_unshear_top_digit_pair ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.secondCompat
  rw [reduction_add_prime_mul, M.firstCompat, M.secondCompat]
  ring

variable [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)

open WeightParameters Truncation3 in
theorem split_top_digit_partition_terms (hW : StandardWindowConventions) {ω : ℕ → ℝ → ℝ≥0} (hω : IsDecreasingProfile n ω) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) :
    (layeredDigitSum S n ω (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n ω secondCoord) ⊞₂ partitionValue W (pair2 M.E₁ M.R) =
        (layeredDigitSum S n (truncatedProfile ω n) (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n ω secondCoord) ⊞₂
          partitionValue W M.residueWithLabel ∧
      (layeredDigitSum S n ω (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n ω secondCoord) ⊞₂
          partitionValue W (pair2 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (layeredDigitSum S n (truncatedProfile ω n) (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n ω secondCoord) ⊞₂
          partitionValue W M.rightTopDigitPair := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.nondegenerate_top_digit_pairs
  have hFirstPairIndep : Indep (pair2 firstCoord secondCoord) M.residueWithLabel := Uniform2.linear_independent_of_cover h1
  have hSecondPairIndep : Indep (pair2 firstCoord secondCoord) M.rightTopDigitPair := Uniform2.linear_independent_of_cover h2
  refine ⟨?_, ?_⟩
  · refine absorb_lower_digits_into_profile S hW hω (fun o => M.firstCompat o) (nondegenerate_update_unimodular hCoordPairNondeg _) ?_
    refine hFirstPairIndep.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) = (firstCoord o' + (v : ZMod (p ^ n)) * secondCoord o', secondCoord o')
    rw [a, b]
  · have hSumCastModPow : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o := by
      intro o
      rw [reduction_eq_castHom, map_add, map_mul, map_natCast, ← reduction_eq_castHom, ← reduction_eq_castHom, M.firstCompat, M.secondCompat]
      push_cast
      ring
    refine absorb_lower_digits_into_profile S hW hω hSumCastModPow (nondegenerate_update_unimodular hCoordPairNondeg _) ?_
    refine hSecondPairIndep.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o, secondCoord o) = (firstCoord o' + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o', secondCoord o')
    rw [a, b]

def transformedFamily2 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (layeredDigitSum S (n + 1) (WeightParameters.upperStageProfile t lam e om n) M.E₁ ⊞₂ layeredDigitSum S (n + 1) (WeightParameters.lowerStageProfile t lam e om n) M.E₂) ⊞₂
    partitionValue W M.R

def rightLiftedProfileSum (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (layeredDigitSum S (n + 1) (WeightParameters.upperStageProfile t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      layeredDigitSum S (n + 1) (WeightParameters.lowerStageProfile t lam e om n) M.E₂) ⊞₂ partitionValue W M.R'

open WeightParameters in
theorem mid_lifted_profile_sums (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e levelParam2 k i₀ n om) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) :
    mid (M.transformedFamily2 S t lam e om) (M.rightLiftedProfileSum S t lam e om) =
      Cone.pairedCone S n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • partitionValue W (fun o => (M.E₁ o, secondCoord o, M.R o, M.R' o)) := by
  exact ZeroEstimates.Nondegeneracy.lifted_midpoint_sum_decomposition S hW h hCoordPairNondeg M.exists_uniform_multiplier_of_lifts M.firstCompat M.secondCompat

open WeightParameters in
theorem shear_profile_approximation_bounds {errorTerm9 ϱ : ℝ} (hH : PairConesNearFixed S n I₀ ![firstCoord, secondCoord] errorTerm9 ϱ) (hW : StandardWindowConventions) {t lam e levelParam2 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e levelParam2 k i₀ n om) (hGammaLe10 : levelParam2 + n ≤ ϱ) (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) :
    nearFixed I₀ (errorTerm9 + 2 * η)
        ((layeredDigitSum S n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n om secondCoord) ⊞₂
          partitionValue W (pair2 M.E₁ M.R)) ∧
      nearFixed I₀ (errorTerm9 + 2 * η)
        ((layeredDigitSum S n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n om secondCoord) ⊞₂
          partitionValue W (pair2 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      nearFixed I₀ (errorTerm9 + 2 * η) (M.transformedFamily2 S t lam e om) ∧ nearFixed I₀ (errorTerm9 + 2 * η) (M.rightLiftedProfileSum S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.controlled_approx_of_same_point
  have hi₀ : i₀ ≤ n := by
    have := h.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : IsDecreasingProfile n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.toBoundedStep
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.omega_le i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : nearFixed I₀ errorTerm9 (layeredDigitSum S n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n om secondCoord) :=
    hH om om hst hst hb hb v
  have hA' : nearFixed I₀ errorTerm9
      (layeredDigitSum S n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum S n om secondCoord) :=
    hH om om hst hst hb hb (v + p)
  have hJointNondegenerate : Uniform2 (pair2 (pair2 M.E₁ M.E₂) (pair2 M.R M.R')) :=
    M.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (pair2 M.E₁ M.E₂) (pair2 M.R M.R') := Uniform2.linear_independent_of_cover hJointNondegenerate
  have hU : Uniform2 (pair2 M.E₁ M.E₂) := hJointNondegenerate.toPaired
  have hIR : Indep M.R (pair2 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have hRPrimeIndepPair : Indep M.R' (pair2 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : Uniform2 (pair2 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := nondegenerate_update_unimodular hU _
  have hRPrimeIndepShiftedPair : Indep M.R' (pair2 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine hRPrimeIndepPair.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have hSumCastModPow2 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o := by
    intro o
    rw [reduction_add_prime_mul, M.firstCompat, M.secondCompat]
    push_cast
    ring
  obtain ⟨-, -, hAuxSpec, haS⟩ := second_profiles_decreasing h
  have hRhoNonneg : 0 ≤ ϱ := by
    have := h.omega_le 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then upperStageProfile t lam e om n i μ - 1 else 0
  have ha₀ : IsDecreasingProfile n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have hCoordEqAddOne : ∀ i, ∀ μ ∈ admissibleWindow p, upperStageProfile t lam e om n i μ = (a₀ + Cone.prefixProfile (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := profile_hypothesis_holds h hμ0
    have hca := int_step_coe_eqs h hμ0 i
    simp only [Pi.add_apply, Cone.prefixProfile, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have hCoordGeOne : (1 : ℝ≥0) ≤ upperStageProfile t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ realProfile om μ i := (om i μ).coe_nonneg
        have hq := (ExceptionRate.cumulative_bounds_and_interlacing hy i).1
        unfold ExceptionRate.a'
        linarith
      rw [tsub_add_cancel_of_le hCoordGeOne]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : realProfile om μ i = 0 := by simp [realProfile, h.toBoundedStep.2.2.2 i hi₀]
      have hq : ExceptionRate.q e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i i = 0 := by
        unfold ExceptionRate.q ExceptionRate.cappedThreshold
        rw [Finset.Ioo_self, Finset.sum_empty, (ExceptionRate.T_antitone_and_eventually_zero hy).2 i (by omega)]
        split_ifs <;> simp [hy.pos_twisted.le]
      unfold ExceptionRate.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := profile_hypothesis_holds h hμ
        have hca := int_step_coe_eqs h hμ i
        have hq := ExceptionRate.cumulative_bounds_and_interlacing hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ hRhoNonneg
        unfold ExceptionRate.a'
        have := h.omega_le i μ
        have : realProfile om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [WeightParameters.upperStageProfile, WeightParameters.intStep, hμ, hRhoNonneg]
    · simpa using hRhoNonneg
  have hbc : ∀ i μ, (lowerStageProfile t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := profile_hypothesis_holds h hμ
        have hca := int_step_coe_eqs h hμ i
        have hq := ExceptionRate.cumulative_bounds_and_interlacing hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold ExceptionRate.c'
        have := h.omega_le i μ
        have : realProfile om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [WeightParameters.lowerStageProfile, WeightParameters.intStep, hμ, hRhoNonneg]
    · rw [hAuxSpec.2.2.2 i (not_lt.1 hi)]
      simpa using hRhoNonneg
  refine ⟨((hA.box (approx_restriction_of_partition_dist M.baseCongr M.controlled_approx_of_same_point)).mono (by linarith)),
    ((hA'.box (approx_restriction_of_partition_dist M.shiftedCongr M.hApproxBound2)).mono (by linarith)), ?_, ?_⟩
  · have heq := transfer_unit_layer_to_partition S hW (A := M.E₁) (B := M.E₂) (residueMap5 := M.R)
      (primaryForm := fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (F₂ := secondCoord) ha₀ hAuxSpec hCoordEqAddOne M.firstCompat M.secondCompat hU hIR
    unfold transformedFamily2
    rw [heq]
    exact ((hH a₀ (lowerStageProfile t lam e om n) ha₀ hAuxSpec hb₀ hbc v).box (approx_restriction_of_partition_dist M.baseCongr M.controlled_approx_of_same_point)).mono (by linarith)
  · have heq := transfer_unit_layer_to_partition S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (residueMap5 := M.R') (primaryForm := fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) (F₂ := secondCoord) ha₀ hAuxSpec hCoordEqAddOne
      hSumCastModPow2 M.secondCompat hU' hRPrimeIndepShiftedPair
    unfold rightLiftedProfileSum
    rw [heq]
    exact ((hH a₀ (lowerStageProfile t lam e om n) ha₀ hAuxSpec hb₀ hbc (v + p)).box (approx_restriction_of_partition_dist M.shiftedCongr M.hApproxBound2)).mono
      (by linarith)

end ShearLiftData

private theorem linear_form_determined_by_digit_set (H N' : ℕ) (v : ℤ) : determinedBy (shiftedDigitCombination H N' v) (restrictTo (sourceDigitIndices H N')) := by
  intro ω ω' h
  have h₀ : ω (digitIndex H 0) = ω' (digitIndex H 0) := by
    simpa [restrictTo] using congrFun h ⟨digitIndex H 0, by simp [sourceDigitIndices]⟩
  have h₁ : ω (digitIndex N' 1) = ω' (digitIndex N' 1) := by
    simpa [restrictTo] using congrFun h ⟨digitIndex N' 1, by simp [sourceDigitIndices]⟩
  have h₂ : ω (digitIndex N' 2) = ω' (digitIndex N' 2) := by
    simpa [restrictTo] using congrFun h ⟨digitIndex N' 2, by simp [sourceDigitIndices]⟩
  simp only [shiftedDigitCombination, packedDigitValue, digitDifference, lift2, coord2, h₀, h₁, h₂]

theorem ShiftedResidueDecomposition.exists_shear_lift_data {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hWitness : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hHPos3 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {τ : ℝ} (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ShiftedResidueDecomposition p n H N' v firstCoord secondCoord τ) (W : ResidueClosureModel p) :
    Nonempty (ShearLiftData W n v firstCoord secondCoord (sourceDigitIndices H N') (shiftedDigitCombination H N' v) (shiftedDigitCombination H N' (v + p))
      (2 * hKBound6 τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.dist_partition_element_le hH hN hHp hWitness hv' hHPos3 hQ hCoordPairNondeg hSmallTermBound hτ₁ W
  exact ⟨{
    ρ := Fin (remainderCount p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    exists_uniform_multiplier_of_lifts := L.exists_uniform_multiplier_of_lifts
    firstCompat := L.firstCompat
    secondCompat := L.secondCompat
    baseCongr := linear_form_determined_by_digit_set H N' v
    shiftedCongr := linear_form_determined_by_digit_set H N' (v + p)
    controlled_approx_of_same_point := h₁
    hApproxBound2 := h₂
    hAdditionalBound2 := h₃ }⟩

end ZeroEstimates
