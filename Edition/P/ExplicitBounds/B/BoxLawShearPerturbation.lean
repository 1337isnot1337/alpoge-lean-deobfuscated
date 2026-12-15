/- Reading edition
Shows a box law survives adding a bounded function of the other coordinates to one
coordinate, with error 2N/exp(z), and deduces the integer row-operation case.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.PrimeCoordinates.L.LocalityOfRandomVariables
import P.Auxiliary.T.TotalVariationBoxAndQuotRemBounds
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

def BoxLawShear : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π : ℝ), ApproxProductUniform Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    ApproxProductUniform (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def BoxLawRowOp : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π : ℝ), ApproxProductUniform Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  ApproxProductUniform (updateLinearCombination Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem tv_le_map_equiv {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    totalVariationDistance μ ν ≤ totalVariationDistance (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    total_variation_map_le (μ.map e) (ν.map e) e.symm

private theorem pi_box_split_at {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => box_estimate_of_components (z β)).map (Equiv.funSplitAt α ℤ) =
      (box_estimate_of_components (z α)).prod (Measure.pi fun b : {b // b ≠ α} => box_estimate_of_components (z b)) := by
  have h := PiMeasureBox.map_pi_eval_prod_eq (fun β => box_estimate_of_components (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => box_estimate_of_components (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => box_estimate_of_components (z b) :=
    PiMeasureBox.map_pi_comp_embedding _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => box_estimate_of_components (z β)) α).map_eq, h'] at h
  exact h

private theorem pi_box_tail_zero {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => box_estimate_of_components (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => box_estimate_of_components (w b)) (PiMeasureBox.box_measure_outside_zero (w b))]
  simp

theorem box_law_shear : BoxLawShear := by
  intro σ _ _ Z z π h α f hf N hN
  have hNBound : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => box_estimate_of_components (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (PrimeCoordinates.Loc.stack h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_local_family h.1
  have hDistEq : jointLaw (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (jointLaw Z).map g := by
    rw [jointLaw, jointLaw, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : totalVariationDistance (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (tv_le_map_equiv _ _ s).trans ?_
    rw [hsg, pi_box_split_at]
    have hs := tvDist_skew_prod_le (box_estimate_of_components (z α)) (box_estimate_of_components (z α))
      (Measure.pi fun b : {b // b ≠ α} => box_estimate_of_components (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (tvDist_box_translate_le (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [pi_box_tail_zero, add_zero] at hs
  have : IsProbabilityMeasure (jointLaw Z) := by unfold jointLaw; infer_instance
  rw [hDistEq]
  exact (total_variation_triangle _ _ _).trans (add_le_add ((total_variation_map_le _ _ _).trans h.2) hshift)

theorem box_law_row_op : BoxLawRowOp := by
  intro σ _ _ Z z π h α γ hNonzero χ
  have key := box_law_shear Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNonzero.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v hWitness => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hWitness γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [updateLinearCombination] using key

end ArithBounds
