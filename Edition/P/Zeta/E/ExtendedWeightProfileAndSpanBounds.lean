/- Reading edition
Proves within-bounds and shift lemmas for the extended weight system, establishes
band-constancy, monotonicity, unit bound, and cross-energy bound for its step profile, and
bounds exp((kl + kTwo)η) by 3/ε.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.N.NormBoundsForRestrictedFamilies
public import P.Zeta.L.LogGridStepProfiles
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses.ExtendedStepProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

private theorem extended_weight_withinBounds {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (ZetaTheory.DefectVanishesOn.extendedProfile3 m η (-(kl : ℤ)) i).withinBounds m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [ZetaTheory.DefectVanishesOn.extendedProfile3, ZetaTheory.DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [ZetaTheory.DefectVanishesOn.extendedProfile3, ZetaTheory.DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have hMLeJReal : (m : ℝ) ≤ j := by exact_mod_cast hj
    have hIRealNonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [ZetaTheory.DefectVanishesOn.extendedProfile3, ZetaTheory.DefectVanishesOn.shiftedRampWeight]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [ZetaTheory.DefectVanishesOn.extendedProfile3] at hNonzero
    split_ifs at hNonzero with h1 h2
    all_goals first
      | exact absurd rfl hNonzero
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem withinBounds_shift {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (s : ℤ) :
    (P.shift s).withinBounds m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k hNonzero => ?_⟩
  have := hP.2.2.2 j (k - s) hNonzero
  constructor <;> omega

private theorem kl_add_kTwo_mul_eta_lt {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl logTwoSteps : ℕ}
    (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) (hkLeLam : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + logTwoSteps : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [hkLeLam]; exact Nat.ceil_lt_add_one he
  have c2 : (logTwoSteps : ℝ) < Real.log 2 / η + 1 := by rw [hKTwoLower]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem extended_step_profile_properties {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl logTwoSteps : ℕ} (hm : 1 ≤ m) (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) (hkLeLam : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).IsBandConstant ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ∧
      ZeroEstimates.IsDecreasingProfile m ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ∧
      (∀ j μ, (extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → crossEnergy n ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (extendedProfile3 m η (-(kl : ℤ)) i).withinBounds m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := extended_weight_withinBounds hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hCeilEq : (⌈Real.log 2 / η⌉ : ℤ) = (logTwoSteps : ℤ) := by
    rw [hKTwoLower]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.succ_pred_eq_of_pos2 h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η =
      ((extendedProfile3 m η (-(kl : ℤ)) i).shift (kl : ℤ)).toBoundedStep (h * Real.exp (-(kl * η))) η := by
    rw [← WeightSystem.toBoundedStep_rescale_eq_shift _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have hKlSpec := withinBounds_shift hP (kl : ℤ)
  have hNegKlStepMem : (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).IsBandConstant ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) := by
    rw [hst]
    refine WeightSystem.toBoundedStep_adapted hKlSpec (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + logTwoSteps : ℕ) : ℤ)
    rw [hCeilEq]
    push_cast
    omega
  have hIs := WeightSystem.toBoundedStep_isBounded hP h η
  have h1 : ∀ j μ, (extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η j μ ≤ 1 := by
    intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨hNegKlStepMem, hIs, h1, fun n hn => ?_⟩
  have hNegKlStepSelfEq : crossEnergy n ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) =
      crossEnergy m ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) ((extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η) := by
    unfold crossEnergy
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (extendedProfile3 m η (-(kl : ℤ)) i).toBoundedStep h η j μ = 0 := by
      intro μ
      unfold WeightSystem.toBoundedStep
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [hNegKlStepSelfEq]
  refine (selfPairing_le hNegKlStepMem h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := kl_add_kTwo_mul_eta_lt hη hε hε' hKTwoLower hkLeLam
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem exp_kl_add_kTwo_mul_eta_le {η ε : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl logTwoSteps : ℕ}
    (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) (hkLeLam : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := kl_add_kTwo_mul_eta_lt hη hε hε' hKTwoLower hkLeLam
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end ZetaTheory.Base.AuxiliaryWitnesses.ExtendedStepProfile
