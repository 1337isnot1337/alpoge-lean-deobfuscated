/- Reading edition
Evaluates integratedDegree χ on indicator2 S (χ ⊥ = 0) and val- and top-preserving
maps. For finite-range x, proves step integrability, difference and sum rules (χ ⊥
= 0), full integral (χ ⊥ = χ ⊤ = 0), and monotonicity (χ ⊥ = ψ ⊥ = 0, χ ⊤ = ψ ⊤).
-/

module

public import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L] {x : Filtration2 L}

theorem integratedDegree_indicator {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integratedDegree χ (indicator2 S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((indicator2 S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [step_indicator_of_one_lt S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [step_indicator_of_pos_le_one S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((indicator2 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [step_indicator_of_nonpos S ha, sub_self]
  rw [integratedDegree, pos, neg]
  simp

theorem integratedDegree_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : Filtration2 L) : integratedDegree χ (map2 f hVal ht x) = integratedDegree (fun S => χ (f S)) x := by
  simp only [integratedDegree, step_map, ht]

theorem finite_range_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (map2 f hVal ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrableOn_step_of_finite_volume (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOn_Ioi_step {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  refine (integrableOn_step_of_finite_volume hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrableOn_Iic_step_sub_top (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  refine (integrableOn_step_of_finite_volume hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem integratedDegree_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S - ψ S) x = integratedDegree χ x - integratedDegree ψ x := by
  simp only [integratedDegree, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrableOn_Ioi_step hx h₀) (integrableOn_Ioi_step hx h₀'),
    integral_sub (integrableOn_Iic_step_sub_top hx χ) (integrableOn_Iic_step_sub_top hx ψ)]
  ring

theorem integratedDegree_sum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integratedDegree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedDegree (χ i) x := by
  simp only [integratedDegree, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrableOn_Ioi_step hx (h₀ i),
    integral_finsetSum _ fun i _ => integrableOn_Iic_step_sub_top hx (χ i)]

theorem integratedDegree_eq_integral2 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : integratedDegree χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_step_of_finite_range hx χ h₀ h₁), compl_Ioi, integratedDegree]
  simp only [h₁, sub_zero]

theorem integratedDegree_mono {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedDegree χ x ≤ integratedDegree ψ x := by
  rw [← sub_nonneg, ← integratedDegree_sub hx h₀' h₀, integratedDegree_eq_integral2 hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end Filtration2
end AuxiliaryTheory
