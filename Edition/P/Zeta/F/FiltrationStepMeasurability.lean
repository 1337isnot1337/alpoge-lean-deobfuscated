/- Reading edition
Proves that a filtration step function has measurable level sets. With finite range it
is top far enough to the left and bottom far enough to the right, and composing it with
any real function is measurable. The height of the Frobenius lift along the steps is
integrable when the stated volume is zero.
Warning: `hPointValueZero` is the volume being zero, not a point value. Suffixes in
shared names such as `Filtration2` and `volume3` carry no meaning.
-/

module

public import P.Zeta.R.RebasedAndComposedFrobeniusLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.StepMeasurability

open AuxiliaryTheory

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem exists_step_eq_top_of_finite_range {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.isFiltration_step.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.isFiltration_step.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem eventually_step_eq_bot_of_finite_range {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.isFiltration_step.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.isFiltration_step.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem measurableSet_step_preimage (y : Filtration2 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.isFiltration_step.anti hc.1
  have h2 : y.step z ≤ y.step c := y.isFiltration_step.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem measurable_comp_step_of_finite_range2 {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have hPreimageEqUnionFibres : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [hPreimageEqUnionFibres]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    measurableSet_step_preimage y S

theorem integrable_heightAt_frobeniusLift_step {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toMeasuredLattice.X}
    (hk : v.volume3 k = 0) : Integrable fun β : ℝ => v.T.heightAt (v.placeImage (y.step β)) k.pt.1 := by
  have hPointValueZero : v.T.toMeasuredLattice.volume3 k.pt.1 = 0 := hk
  have hTopLiftHeightZero : v.T.heightAt (v.placeImage ⊤) k.pt.1 = 0 := by
    have h := Closed2.heightAt_origin_pow (T := v.T) (ι := Unit) k.pt.2
    rw [Closed2.pow_unit, hPointValueZero, mul_zero] at h
    rw [v.lift_top2]
    exact h
  have hBotLiftHeightZero : v.T.heightAt (v.placeImage ⊥) k.pt.1 = 0 := by
    rw [v.lift_bot]
    exact Closed2.heightAt_bot k.pt.2
  obtain ⟨a, ha⟩ := exists_step_eq_top_of_finite_range hy
  obtain ⟨b, hb⟩ := eventually_step_eq_bot_of_finite_range hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.heightAt (v.placeImage S) k.pt.1|).bddAbove
  have hmeas := measurable_comp_step_of_finite_range2 hy fun S => v.T.heightAt (v.placeImage S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), hTopLiftHeightZero, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), hBotLiftHeightZero, abs_zero]

end ZetaTheory.ScalarExtensionEquiv.StepMeasurability
