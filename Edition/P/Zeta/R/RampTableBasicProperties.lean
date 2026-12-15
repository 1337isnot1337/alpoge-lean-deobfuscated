/- Reading edition
Establishes nondegeneracy of standard digit coordinates and basic properties of the ramp
table, namely validity, vanishing off the window, domination, and a one-step bound by the
positive part.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
public import P.ZeroEstimates.P.ProjectiveAveragesWithPartitionTerms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem digit_coords_nondegenerate : Uniform2 (digitIndex (p := p) ι r) := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p 0) l) ω) = digitIndex (p := p) ι r := by
    funext ω l
    simp only [digitIndex]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

omit [W.IsDense] in
theorem decreasing_profiles_descending_family (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) : IsDecreasingTable 1 (descendingProfileFamily r 1 (indicatorWeight U)) := by
  intro i
  have h := ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : descendingProfileFamily r 1 (indicatorWeight U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext k μ
    simp only [descendingProfileFamily, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ h

theorem ramp_table_vanish_off : ∀ i j, ∀ μ ∉ U, descendingProfileFamily r 1 (indicatorWeight U) i j μ = 0 := by
  intro i j μ hμ
  simp only [descendingProfileFamily, Pi.smul_apply]
  unfold ZeroEstimates.Cone.prefixProfile
  split_ifs
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  · simp

theorem ramp_table_dominated : isInterlaced p (descendingProfileFamily r 1 (indicatorWeight U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [descendingProfileFamily, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [descendingProfileFamily, Pi.smul_apply]
    unfold ZeroEstimates.Cone.prefixProfile
    rw [if_neg (by omega)]
    simp

theorem ramp_table_step_bound : isGapBounded p (fun μ => μ.toNNReal) (descendingProfileFamily r 1 (indicatorWeight U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) j μ ≤ μ.toNNReal := by
    unfold ZeroEstimates.Cone.prefixProfile
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [indicatorWeight, Set.indicator_of_mem hμ]
      · simp [indicatorWeight, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [descendingProfileFamily, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
