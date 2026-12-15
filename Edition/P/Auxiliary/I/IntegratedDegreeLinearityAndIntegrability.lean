/- Reading edition
Proves integrability of degree functions along finite-range filtrations and shows the
integrated degree is additive, subtractive, finitely summable and monotone, also computing
it on Boolean indicator filtrations.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L] {x : Filtration2 L}

theorem integratedDegree_boolIndicator {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integratedDegree χ (indicator2 S) = χ S := by
  have e1 : EqOn (fun a => χ ((indicator2 S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [step_indicator, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((indicator2 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [step_indicator_of_nonpos S ha, sub_self]
  rw [integratedDegree, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem integratedDegree_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : Filtration2 L) :
    integratedDegree χ (map2 f hWitness ht x) = integratedDegree (fun S => χ (f S)) x := by
  simp only [integratedDegree, step_map, ht]

theorem finite_range_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (map2 f hWitness ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (step_map f hWitness ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem measurable_comp_step2 (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOn_step_of_finite_volume (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (measurable_comp_step2 hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem integrableOn_Ioi_step {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  exact (integrableOn_step_of_finite_volume hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem integrableOn_Iic_step_sub_top (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  exact (integrableOn_step_of_finite_volume hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem integratedDegree_add {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S + ψ S) x = integratedDegree χ x + integratedDegree ψ x := by
  simp only [integratedDegree, add_sub_add_comm]
  rw [integral_add (integrableOn_Ioi_step hx h₀) (integrableOn_Ioi_step hx h₀'),
    integral_add (integrableOn_Iic_step_sub_top hx χ) (integrableOn_Iic_step_sub_top hx ψ)]
  ring

theorem integratedDegree_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S - ψ S) x = integratedDegree χ x - integratedDegree ψ x := by
  rw [eq_sub_iff_add_eq, ← integratedDegree_add hx (by simp [h₀, h₀']) h₀']
  simp

theorem integratedDegree_sum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integratedDegree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedDegree (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integratedDegree]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact integratedDegree_add hx (h₀ i) (by simp [h₀])

theorem integratedDegree_eq_integral2 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    integratedDegree χ x = ∫ a, χ (x.step a) := by
  simp only [integratedDegree, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrableOn_Iic_step_sub_top hx χ)
    (integrableOn_Ioi_step hx h₀)

theorem integratedDegree_mono {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedDegree χ x ≤ integratedDegree ψ x := by
  simp only [integratedDegree, ← h₁]
  exact add_le_add
    (setIntegral_mono (integrableOn_Ioi_step hx h₀) (integrableOn_Ioi_step hx h₀') le)
    (setIntegral_mono (integrableOn_Iic_step_sub_top hx χ) (h₁ ▸ integrableOn_Iic_step_sub_top hx ψ)
      fun a => sub_le_sub_right (le a) _)

end Filtration2
end AuxiliaryTheory
