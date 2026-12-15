import RationalAbc.BoxRenaming
import RationalAbc.UniformRemainders
import RationalAbc.TupleCoupling
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# A shear of an approximately uniform integer box

Project 11, P.M68437, with the tuple definitions of P.M63113.
If a row α is translated by a function of the *other* rows, conditioning
on those rows reduces the change in law to a one-dimensional translation.
The input can already be π away from the box in total variation. The
bound on the translating function is required only on the ideal box.

For the node χ of an interpolation family the translation is χ times
row γ, with γ ≠ α. The ratio of the two box scales controls the error.
BoxNodes uses the estimate to lower the coupling threshold.
-/

open MeasureTheory
noncomputable section
namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates

-- P.M63113:12–19,31–32.
abbrev IntegerSample := Outcome → ℤ

variable {σ : Type} [Fintype σ]

def tupleLaw (Z : σ → IntegerSample) : Measure (σ → ℤ) := measure.map fun ω α => Z α ω

def NearBox (Z : σ → IntegerSample) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, IsLocal (Z α)) ∧ variation (tupleLaw Z) (Measure.pi fun α => boxLaw (z α)) ≤ π

def updateRow [DecidableEq σ] (Z : σ → IntegerSample) (α γ : σ) (β χ : ℤ) : σ → IntegerSample :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

/-- Vary just one row by a bounded amount independent of that row. -/
def ShiftEstimate : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerSample)
  (z : σ → ℝ) (π : ℝ), NearBox Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    NearBox (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

/-- Add a multiple of a distinct row. -/
def ShearEstimate : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerSample)
  (z : σ → ℝ) (π : ℝ), NearBox Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  NearBox (updateRow Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem variation_equiv_le {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    variation μ ν ≤ variation (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    variation_map_le (μ.map e) (ν.map e) e.symm

/-- Split off the coordinate that will change. -/
private theorem split_box {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => boxLaw (z β)).map (Equiv.funSplitAt α ℤ) =
      (boxLaw (z α)).prod (Measure.pi fun b : {b // b ≠ α} => boxLaw (z b)) := by
  have h := Box.split_independent_coordinate (fun β => boxLaw (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => boxLaw (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => boxLaw (z b) :=
    Box.project_injective _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => boxLaw (z β)) α).map_eq, h'] at h
  exact h

/-- The conditioning variables lie in their own boxes almost surely. -/
private theorem outside_box_null {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => boxLaw (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => boxLaw (w b)) (Box.boxLaw_outside (w b))]
  simp

theorem shift_estimate : ShiftEstimate := by
  intro σ _ _ Z z π h α f hf N hN
  have bound_nonneg : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => boxLaw (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (IsLocal.tuple h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl : Measurable fun ω β => Z β ω := Measurable.of_eval fun β => (h.1 β).measurable
  have shift_law : tupleLaw (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (tupleLaw Z).map g := by
    rw [tupleLaw, tupleLaw, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  -- In split coordinates, g is a translation on each fibre.
  have hshift : variation (P.map g) P ≤ 2 * N / Real.exp (z α) := by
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
    refine (variation_equiv_le _ _ s).trans ?_
    rw [hsg, split_box]
    have hs := variation_of_parameterized_map (boxLaw (z α)) (boxLaw (z α))
      (Measure.pi fun b : {b // b ≠ α} => boxLaw (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (variation_translate_boxLaw (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [outside_box_null, add_zero] at hs
  -- Data processing charges the original discrepancy π only once.
  have : IsProbabilityMeasure (tupleLaw Z) := by unfold tupleLaw; infer_instance
  rw [shift_law]
  exact (variation_triangle _ _ _).trans (add_le_add ((variation_map_le _ _ _).trans h.2) hshift)

theorem shear_estimate : ShearEstimate := by
  intro σ _ _ Z z π h α γ ne χ
  have key := shift_estimate Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr ne.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v box => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (box γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [updateRow] using key

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates
