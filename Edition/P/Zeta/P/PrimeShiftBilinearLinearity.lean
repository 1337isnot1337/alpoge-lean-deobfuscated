/- Reading edition
Defines a bilinear prime-shift correlation over a finite group. Proves
additivity, scalar linearity and finite-sum linearity in each argument, with a
measurability and boundedness hypothesis where the integral needs it. Also
proves finite-sum and scalar linearity for dampedMass and mass2. Then writes
stepSum as a sum of one-component shifted step profiles and proves those
profiles measurable and bounded.
Name warnings: ShiftChainCondition defines measurability and boundedness for
each group element. It defines no shift condition and no chain condition.
shiftedStepCoeff returns a profile family supported at one component, not a
scalar coefficient.
-/

module

public import P.Zeta.P.PrimeShiftCorrelationEstimates
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def primeShiftBilinear (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem primeShiftCorrelation_eq_bilinear_diag (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    ZetaTheory.primeShiftCorrelation sh K0 T f = primeShiftBilinear sh K0 T f f := rfl

def ShiftChainCondition (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem measurable_bounded_zero : ShiftChainCondition (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem ShiftChainCondition.add {f g : G → ℝ → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) : ShiftChainCondition (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem ShiftChainCondition.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : ShiftChainCondition f) : ShiftChainCondition (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem shift_chain_condition_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, ShiftChainCondition (f i)) :
    ShiftChainCondition (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (measurable_bounded_zero : ShiftChainCondition (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem intervalIntegrable_of_measurable_bounded {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem intervalIntegrable_shifted_product_exp {f g : G → ℝ → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    intervalIntegrable_of_measurable_bounded hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem intervalIntegrable_mul_exp2 {f : G → ℝ → ℝ} (hf : ShiftChainCondition f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (intervalIntegrable_of_measurable_bounded hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem primeShiftBilinear_zero_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    primeShiftBilinear sh K0 T 0 g = 0 := by
  simp [primeShiftBilinear]

theorem primeShiftBilinear_zero_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    primeShiftBilinear sh K0 T f 0 = 0 := by
  simp [primeShiftBilinear]

theorem primeShiftBilinear_add_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : ShiftChainCondition f) (hf' : ShiftChainCondition f') (hg : ShiftChainCondition g) :
    primeShiftBilinear sh K0 T (f + f') g = primeShiftBilinear sh K0 T f g + primeShiftBilinear sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (intervalIntegrable_shifted_product_exp hf hg τ τ' a T)
      (intervalIntegrable_shifted_product_exp hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [primeShiftBilinear, key, mul_add, Finset.sum_add_distrib]

theorem primeShiftBilinear_add_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) (hg' : ShiftChainCondition g') :
    primeShiftBilinear sh K0 T f (g + g') = primeShiftBilinear sh K0 T f g + primeShiftBilinear sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (intervalIntegrable_shifted_product_exp hf hg τ τ' a T)
      (intervalIntegrable_shifted_product_exp hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [primeShiftBilinear, key, mul_add, Finset.sum_add_distrib]

theorem primeShiftBilinear_sum_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, ShiftChainCondition (f i)) {g : G → ℝ → ℝ} (hg : ShiftChainCondition g) :
    primeShiftBilinear sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, primeShiftBilinear sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeShiftBilinear_zero_left]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ShiftChainCondition (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      primeShiftBilinear_add_left sh K0 T (hf a (Finset.mem_insert_self a s)) (shift_chain_condition_sum s f hs) hg, ih hs]

theorem primeShiftBilinear_sum_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : ShiftChainCondition f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, ShiftChainCondition (g i)) :
    primeShiftBilinear sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, primeShiftBilinear sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeShiftBilinear_zero_right]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ShiftChainCondition (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      primeShiftBilinear_add_right sh K0 T hf (hg a (Finset.mem_insert_self a s)) (shift_chain_condition_sum s g hs), ih hs]

theorem primeShiftBilinear_smul_left (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    primeShiftBilinear sh K0 T (c • f) g = c * primeShiftBilinear sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [primeShiftBilinear, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem primeShiftBilinear_smul_right (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    primeShiftBilinear sh K0 T f (c • g) = c * primeShiftBilinear sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [primeShiftBilinear, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem dampedMass_finset_sum (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, ShiftChainCondition (f i)) : dampedMass T (∑ i ∈ s, f i) = ∑ i ∈ s, dampedMass T (f i) := by
  unfold dampedMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => intervalIntegrable_mul_exp2 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem mass_sum (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, ShiftChainCondition (f i)) : mass2 T (∑ i ∈ s, f i) = ∑ i ∈ s, mass2 T (f i) := by
  unfold mass2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; intervalIntegrable_of_measurable_bounded h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem dampedMass_smul (T c : ℝ) (f : G → ℝ → ℝ) : dampedMass T (c • f) = c * dampedMass T f := by
  simp only [dampedMass, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem mass_smul (T c : ℝ) (f : G → ℝ → ℝ) : mass2 T (c • f) = c * mass2 T f := by
  simp only [mass2, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def shiftedStepCoeff {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (component2 : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if component2 i = τ then shiftedStepFunction η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem weightedSum_eq_sum_coefficientSlots {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (component2 : ι → G) (num start : ι → ℕ) :
    stepSum η φ component2 num start = ∑ i, shiftedStepCoeff η φ component2 num start i := by
  classical
  funext τ u
  simp only [stepSum, shiftedStepCoeff, Finset.sum_apply, Finset.sum_filter]

theorem measurable_firstVariableCoeff (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (shiftedStepFunction η ψ s) := by
  unfold shiftedStepFunction
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem abs_firstVariableCoeff_le {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |shiftedStepFunction η ψ s u| ≤ C := by
  unfold shiftedStepFunction
  split_ifs
  · exact hψ _
  · simpa using hC

theorem coefficientSlot_shiftChain {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (component2 : ι → G) (num start : ι → ℕ) (i : ι) :
    ShiftChainCondition (shiftedStepCoeff η φ component2 num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold shiftedStepCoeff
    split_ifs
    · exact measurable_firstVariableCoeff _ _ _
    · exact measurable_const
  · unfold shiftedStepCoeff
    split_ifs
    · exact abs_firstVariableCoeff_le (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end ZetaTheory.ParameterEstimates
