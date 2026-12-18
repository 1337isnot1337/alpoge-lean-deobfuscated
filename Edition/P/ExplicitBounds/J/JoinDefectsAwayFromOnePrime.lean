/- Reading edition
Bounds weighted join defects over prime sets avoiding a fixed prime, proves the
adjusted-degree join/meet bound, and proves shifted-relation estimates, including
join/meet bounds when the fixed prime does not divide the modulus and a summed gap
bound for pairwise coprime moduli.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.S.ShiftedUnitJoinsAndRelationRecovery
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds
import P.Auxiliary.S.ShiftedUnitRelationInequalities
import P.ExplicitBounds.W.WeightedShiftedRelationInequalities

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone
open AuxiliaryTheory.GrowthScaleModels.AdmissibleModelData (primeFactorFinset)

private theorem sum_join_defects_le_away {A : ArithmeticModel} (d : DegreeTheory A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.Generated U) (hU' : A.Generated U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ joinDefectAway A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ LatticeReductionBounds.totalJoinDefect A U U' :=
    (LocalRelations.summable_log_mul_join_defect d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold joinDefectAway
  linarith

private theorem not_mem_prime_support_of_not_dvd {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ primeFactorFinset m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem shifted_relation_gap_le_defects {A : ArithmeticModel} (d : DegreeTheory A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.Generated U) (hU' : A.Generated U') :
    Real.log m * φ * ValuedLattice.rel U U' - LatticeReductionBounds.shiftedRelation A m φ U U' ≤
      ∑ ℓ ∈ primeFactorFinset m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', LatticeReductionBounds.log_mul_eq_sum_prime_weights]
  simp only [LatticeReductionBounds.shiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact LatticeReductionBounds.log_weighted_sum_mono fun ℓ =>
    LocalRelations.mul_rel_le_localShiftedRel_add_defect ℓ d (LatticeReductionBounds.mul_factorization_nonneg2 hφ ℓ) hU hU'

theorem adjusted_degree_join_meet_bound : AdjustedDegreeJoinMeetBound := by
  intro A d q n S T hS hT
  refine ⟨by simpa using sum_join_defects_le_away d q hS hT (Finset.notMem_empty q), ?_⟩
  have hDegreeSpec := d.degree_defect_bound hS hT
  have hb := mul_le_mul_of_nonneg_left (ArithmeticModel.localHeight_sup_inf_lower q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at hDegreeSpec
  unfold adjustedDegree3 joinDefectAway LatticeReductionBounds.totalJoinDefect
  linarith

theorem shifted_relation_bounds : ShiftedRelationBounds := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact LatticeReductionBounds.log_weighted_sum_mono fun ℓ =>
      have hLocal6 := LatticeReductionBounds.mul_factorization_nonneg2 hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (LocalRelations.rel_shifted_unit_ne_top (A.pure2 ℓ U).1.2.1 (hLocal6.trans hle') _)
        ((A.pl ℓ).T.rel_anti_right _ (ClosedSubmoduleTheory.joinShiftedUnit_antitone hle' _))
  · have hs := sum_join_defects_le_away d q hU hU' (not_mem_prime_support_of_not_dvd hq)
    have hLocal6 := LatticeReductionBounds.mul_factorization_nonneg2 (m := m) hφ
    have hsup : LatticeReductionBounds.shiftedRelation A m φ (U ⊔ U') V ≤ LatticeReductionBounds.shiftedRelation A m φ U V +
        LatticeReductionBounds.shiftedRelation A m φ U' V +
        ∑ ℓ ∈ primeFactorFinset m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [LatticeReductionBounds.shiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
      exact LatticeReductionBounds.log_weighted_sum_mono
          fun ℓ => LocalRelations.localShiftedRel_sup_le ℓ d (hLocal6 ℓ) hU hU' V
    have hinf : LatticeReductionBounds.shiftedRelation A m φ V (U ⊓ U') ≤ LatticeReductionBounds.shiftedRelation A m φ V U +
        LatticeReductionBounds.shiftedRelation A m φ V U' +
        ∑ ℓ ∈ primeFactorFinset m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [LatticeReductionBounds.shiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
      exact LatticeReductionBounds.log_weighted_sum_mono
          fun ℓ => LocalRelations.localShiftedRel_inf_right_le ℓ d (hLocal6 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have hPairwiseDisjoint : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => primeFactorFinset (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ hMemOther =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 hMemOther)
    have hq' : q ∉ Finset.univ.biUnion fun f => primeFactorFinset (m f) := by
      simpa using fun f => not_mem_prime_support_of_not_dvd (hq f)
    refine (Finset.sum_le_sum fun f _ => shifted_relation_gap_le_defects d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion hPairwiseDisjoint]
    exact sum_join_defects_le_away d q hU hU' hq'

end ArithBounds.LocalDegreeBounds
