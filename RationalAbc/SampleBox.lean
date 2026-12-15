import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.UniformOn

/-!
# Coordinate laws and the symmetric integer box

The experiment samples an integer uniformly from the integers of absolute
value at most exp z. We will compare its reduction modulo q with a uniform
residue. The product laws let us pass between one coordinate, a tuple of
independent coordinates, and an extension by one more coordinate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace RationalAbcReading.Preliminary.ResidueSampling

-- Project 11 · P.M02194 · lines 14–15
-- The distance is the supremum over events, with no factor of two.
noncomputable def variation {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def boxLaw (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

namespace Box

-- Project 11 · P.M66599 · lines 12–70
section Pi
variable {α : Type} [MeasurableSpace α] {σ τ : Type} [Fintype σ] [Fintype τ]
  (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]

theorem project_injective (e : τ ↪ σ) :
    (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq

-- A coordinate omitted by the embedding is independent of the selected tuple.
theorem split_independent_coordinate (a : σ) (e : τ → σ) (he : ∀ b, e b ≠ a) :
    (Measure.pi μ).map (fun x => (x a, fun b => x (e b))) =
      ((Measure.pi μ).map fun x => x a).prod ((Measure.pi μ).map fun x b => x (e b)) := by
  classical
  have hi : iIndepFun (fun (s : σ) (x : σ → α) => x s) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have hd : Disjoint ({a} : Finset σ) (Finset.univ.image e) := by simpa using he
  have h : IndepFun (fun x : σ → α => x a) (fun x b => x (e b)) (Measure.pi μ) :=
    (hi.indepFun_finset _ _ hd fun s => measurable_pi_apply s).comp
    (φ := fun y : ({a} : Finset σ) → α => y ⟨a, Finset.mem_singleton_self a⟩)
    (ψ := fun (y : Finset.univ.image e → α) b => y ⟨e b, Finset.mem_image_of_mem e (Finset.mem_univ b)⟩)
    (by fun_prop) (by fun_prop)
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (Measurable.of_eval fun b => measurable_pi_apply (e b)).aemeasurable).1 h

theorem combine_sum_coordinates (ν : τ → Measure α) [∀ b, IsProbabilityMeasure (ν b)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun c => Sum.elim c.1 c.2) = Measure.pi (Sum.elim μ ν) := by
  have : ∀ s, IsProbabilityMeasure (Sum.elim μ ν s) := by rintro (s | s) <;> simp only [Sum.elim] <;> infer_instance
  have h := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : σ ⊕ τ => α) (Sum.elim μ ν)).map_eq
  refine Eq.trans ?_ h
  rfl

-- Use the Option index to put the additional variable at none.
theorem combine_option_coordinates (ν : Measure α) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun c (o : Option σ) => o.elim c.1 c.2) =
      Measure.pi fun o : Option σ => o.elim ν μ := by
  have : ∀ o : Option σ, IsProbabilityMeasure (o.elim ν μ) := by
    rintro (_ | s) <;> simp only [Option.elim] <;> infer_instance
  have hm : Measurable fun (c : α × (σ → α)) (o : Option σ) => o.elim c.1 c.2 := by
    refine Measurable.of_eval ?_
    rintro (_ | s) <;> simp only [Option.elim] <;> fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun (c : α × (σ → α)) (o : Option σ) => o.elim c.1 c.2) ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi fun a => s (some a) := by
    ext c
    simp [Option.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]
  rfl

theorem evaluate_unit (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν :=
  (measurePreserving_eval (fun _ : Unit => ν) ()).map_eq

theorem constant_unit (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν :=
  (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi

-- Project 11 · P.M66599 · lines 72–99
section Box
noncomputable def box (z : ℝ) : Finset ℤ := Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋

theorem zero_mem_box (z : ℝ) : 0 ∈ box z := by
  simp [box, Int.floor_nonneg, (Real.exp_pos z).le]

theorem mem_box_iff {z : ℝ} {x : ℤ} : x ∈ box z ↔ |(x : ℝ)| ≤ Real.exp z := by
  rw [box, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

theorem boxLaw_eq_uniformOn (z : ℝ) : boxLaw z = uniformOn (box z : Set ℤ) := by
  rw [boxLaw, box, Finset.coe_Icc]

theorem boxLaw_probability (z : ℝ) : IsProbabilityMeasure (boxLaw z) := by
  rw [boxLaw_eq_uniformOn]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨0, zero_mem_box z⟩

theorem boxLaw_singleton (z : ℝ) (x : ℤ) :
    boxLaw z {x} = if x ∈ box z then ((box z).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [boxLaw_eq_uniformOn, ← Finset.coe_singleton, uniformOn_apply_finset]
  split_ifs with h
  · simp [Finset.inter_singleton_of_mem h]
  · simp [Finset.inter_singleton_of_notMem h]

theorem boxLaw_outside (z : ℝ) : boxLaw z {x | Real.exp z < |(x : ℝ)|} = 0 := by
  rw [boxLaw_eq_uniformOn, uniformOn_eq_zero_iff (Finset.finite_toSet _)]
  ext x
  simp [mem_box_iff]
end Box

end Box

-- Project 11 · P.M60024 · lines 36–119
instance (z : ℝ) : IsProbabilityMeasure (boxLaw z) := Box.boxLaw_probability z

section Variation
-- Keep the discrete-space arguments of P.M60024, including its elementary lemmas.
set_option linter.unusedSectionVars false
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem variation_nonneg (p q : Measure α) : 0 ≤ variation p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem variation_comm (p q : Measure α) : variation p q = variation q p := by simp only [variation, abs_sub_comm]
@[simp] theorem variation_self (p : Measure α) : variation p p = 0 := by simp [variation]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_sub_le_variation (A : Set α) : |p.real A - q.real A| ≤ variation p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem variation_triangle : variation p r ≤ variation p q + variation q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_variation p q A) (abs_sub_le_variation q r A))
-- A map only tests preimages of events. It cannot increase variation.
theorem variation_map_le (f : α → β) : variation (p.map f) (q.map f) ≤ variation p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_sub_le_variation p q _

private theorem measure_le_add_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (variation p q) := by
  have h := (abs_sub_le_iff.1 (abs_sub_le_variation p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (variation_nonneg p q), ofReal_measureReal, ofReal_measureReal] at h₂
-- Change one marginal at a time, integrating each variation bound.

private theorem prod_real_le_add_variation (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (variation p q + variation p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (variation p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (variation p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (variation_nonneg _ _), ENNReal.toReal_ofReal (variation_nonneg _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem variation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    variation (p.prod p') (q.prod q') ≤ variation p q + variation p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_real_le_add_variation p q p' q' hA
  have h₂ := prod_real_le_add_variation q p q' p' hA
  rw [variation_comm q p, variation_comm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

-- The empty product is trivial. The Option step uses the two-factor estimate.
theorem variation_pi_le [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : variation (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, variation (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], variation (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, variation (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := variation_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [Box.project_injective, Box.project_injective] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => variation (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := variation_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [Box.combine_option_coordinates, Box.combine_option_coordinates, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((variation_prod_le _ _ _ _).trans (add_le_add le_rfl (ih _ _)))
end Variation

end RationalAbcReading.Preliminary.ResidueSampling
