/- Reading edition
Proves measurability, upper-half-line bounds, and interval integrability for shifted step
functions and their exponentially damped products, yielding linearity and sign
compatibility for the mass and damped mass functionals.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ZetaTheory.TargetApprox.MassLinearity

open MeasureTheory

variable {G : Type*}

theorem measurable_first_variable_coeff2 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (shiftedStepFunction η ψ s) := by
  unfold shiftedStepFunction
  exact Measurable.ite measurableSet_Ici
    (measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.sub_const _).div_const _)))
    measurable_const

theorem abs_first_variable_coeff_le_sum (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (B : ℝ) {u : ℝ} (hu : u ≤ B) :
    |shiftedStepFunction η ψ s u| ≤ ∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |ψ k| := by
  unfold shiftedStepFunction
  split_ifs with h
  · refine Finset.single_le_sum (f := fun k => |ψ k|) (fun k _ => abs_nonneg _) ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff]
    refine Nat.floor_le_floor ?_
    rcases lt_trichotomy η 0 with hη | hη | hη
    · have h1 : (u - s * η) / η ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨by linarith, hη.le⟩)
      exact h1.trans (by positivity)
    · simp [hη]
    · rw [abs_of_pos hη]
      exact (div_le_div_of_nonneg_right (by linarith) hη.le).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hη.le)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem first_variable_coeff_nonneg2 {η : ℝ} {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (s : ℕ) (u : ℝ) :
    0 ≤ shiftedStepFunction η ψ s u := by
  unfold shiftedStepFunction
  split_ifs
  · exact hψ _
  · exact le_rfl

theorem measurable_singleStep (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (baseShift : G) (n s : ℕ) (τ : G) :
    Measurable (stepAtom η φ baseShift n s τ) := by
  by_cases h : baseShift = τ
  · have e : stepAtom η φ baseShift n s τ = shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ n) s := by
      funext u; simp [stepAtom, h]
    rw [e]; exact measurable_first_variable_coeff2 _ _ _
  · have e : stepAtom η φ baseShift n s τ = fun _ => 0 := by
      funext u; simp [stepAtom, h]
    rw [e]; exact measurable_const

theorem bounded_above_singleStep (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (baseShift : G) (n s : ℕ) (τ : G) (B : ℝ) :
    ∃ C : ℝ, ∀ u ≤ B, |stepAtom η φ baseShift n s τ u| ≤ C := by
  refine ⟨∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |φ τ ⌊(s : ℝ) * η⌋₊ n k|, fun u hu => ?_⟩
  by_cases h : baseShift = τ
  · simp only [stepAtom, h, ite_true]
    exact abs_first_variable_coeff_le_sum _ _ _ _ hu
  · simp only [stepAtom, h, ite_false, abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem bounded_sum_on_iic {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∃ C : ℝ, ∀ u ≤ B, |h i u| ≤ C) : ∃ C : ℝ, ∀ u ≤ B, |∑ i ∈ s, h i u| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C1, hCOneBound⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨tailBound, hTailBound⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨C1 + tailBound, fun u hu => ?_⟩
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (hCOneBound u hu) (hTailBound u hu))

theorem interval_integrable_of_measurable_abs_le {f : ℝ → ℝ} (hf : Measurable f) {T C : ℝ}
    (hC : ∀ u ∈ Set.uIcc 0 T, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := C) isCompact_uIcc.measure_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact hC u hu

theorem mem_uIcc_zero_bounds {T u : ℝ} (hu : u ∈ Set.uIcc 0 T) : u ≤ |T| ∧ -u ≤ |T| := by
  rcases Set.mem_uIcc.mp hu with h | h
  · exact ⟨h.2.trans (le_abs_self T), by linarith [abs_nonneg T]⟩
  · exact ⟨h.2.trans (abs_nonneg T), by linarith [neg_abs_le T]⟩

theorem intervalIntegrable_shift_mul_exp {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T C D d : ℝ} (hd : 0 ≤ d) (hC : ∀ u ≤ |T|, |f u| ≤ C) (hD : ∀ u ≤ |T|, |g u| ≤ D) :
    IntervalIntegrable (fun u => f (u - d) * g u * Real.exp (-u)) volume 0 T := by
  refine interval_integrable_of_measurable_abs_le (C := C * D * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := mem_uIcc_zero_bounds hu
  rw [abs_mul, abs_mul, Real.abs_exp]
  have h1 := hC (u - d) (by linarith [hu'.1])
  have h2 := hD u hu'.1
  have h3 : Real.exp (-u) ≤ Real.exp |T| := Real.exp_le_exp.mpr hu'.2
  have hCNonneg : 0 ≤ C := (abs_nonneg _).trans h1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCNonneg) h3 (Real.exp_pos _).le (mul_nonneg hCNonneg hD0)

theorem intervalIntegrable_mul_exp {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) :
    IntervalIntegrable (fun u => f u * Real.exp (-u)) volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  refine interval_integrable_of_measurable_abs_le (C := C * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := mem_uIcc_zero_bounds hu
  rw [abs_mul, Real.abs_exp]
  have h1 := hC u hu'.1
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hu'.2) (Real.exp_pos _).le ((abs_nonneg _).trans h1)

theorem intervalIntegrable_of_bounded_le_abs {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  exact interval_integrable_of_measurable_abs_le hf fun u hu => hC u (mem_uIcc_zero_bounds hu).1

variable [Fintype G]

theorem damped_mass_sum {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    dampedMass T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, dampedMass T (Y i) := by
  unfold dampedMass
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi => intervalIntegrable_mul_exp (hm i hi τ) (hb i hi τ)

theorem mass_sum2 {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    mass2 T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, mass2 T (Y i) := by
  unfold mass2
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_finsetSum fun i hi => intervalIntegrable_of_bounded_le_abs (hm i hi τ) (hb i hi τ)

theorem dampedMass_const_mul (T c : ℝ) (Y : G → ℝ → ℝ) :
    dampedMass T (fun τ u => c * Y τ u) = c * dampedMass T Y := by
  unfold dampedMass
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem mass_const_mul (T c : ℝ) (Y : G → ℝ → ℝ) :
    mass2 T (fun τ u => c * Y τ u) = c * mass2 T Y := by
  unfold mass2
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_const_mul _ _

theorem dampedMass_mass_sign_properties (T : ℝ) (Y : G → ℝ → ℝ) (hY : ∀ τ u, 0 ≤ Y τ u) :
    0 ≤ dampedMass T Y * mass2 T Y ∧ (0 ≤ T → 0 ≤ dampedMass T Y ∧ 0 ≤ mass2 T Y) ∧
      (T ≤ 0 → dampedMass T Y ≤ 0 ∧ mass2 T Y ≤ 0) := by
  have hpos : 0 ≤ T → 0 ≤ dampedMass T Y ∧ 0 ≤ mass2 T Y := fun hT =>
    ⟨Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
        mul_nonneg (hY τ u) (Real.exp_pos _).le,
      Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => hY τ u⟩
  have hneg : T ≤ 0 → dampedMass T Y ≤ 0 ∧ mass2 T Y ≤ 0 := fun hT => by
    refine ⟨Finset.sum_nonpos fun τ _ => ?_, Finset.sum_nonpos fun τ _ => ?_⟩
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => mul_nonneg (hY τ u) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => hY τ u
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 T with hT | hT
  · exact mul_nonneg (hpos hT).1 (hpos hT).2
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hT).1 (hneg hT).2

end ZetaTheory.TargetApprox.MassLinearity
