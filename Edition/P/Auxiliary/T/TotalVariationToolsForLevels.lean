/- Reading edition
Bounds total variation of local processes under maps, shifts, and independent
quotient-remainder splits, characterizes BoxLaw and JointlyUniformIndependent up to
inverse-scale error, and combines an approximately independent pair into JointBoxLaw.
-/

module

public import P.Auxiliary.T.TotalVariationBoxAndQuotRemBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ModularEquidistribution
open GrowthScale

theorem isBigO_of_le2 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem const_div_J_small (C : ℝ) : R.IsInverseScaleError fun i => C / R.J i := by
  simpa only [mul_one_div, IsInverseScaleError] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem eventually_J_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendsto_scale_atTop.eventually_gt_atTop 0

theorem small_of_J_mul_le_exp {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.IsInverseScaleError fun i => 2 * u i / Real.exp (z i) := by
  refine isBigO_of_le2 (const_div_J_small 2) (fun i => by positivity) ?_
  filter_upwards [hu, eventually_J_pos] with i h hJPos
  rw [div_le_div_iff₀ (Real.exp_pos _) hJPos]
  linarith

theorem map_map_loc {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : SampleDomain → α}
    (l : Loc Z) (f : α → β) : (uniformProductMeasure.map Z).map f = uniformProductMeasure.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (measurable_of_local l)

theorem tv_map_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : SampleDomain → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    totalVariationDistance (uniformProductMeasure.map fun ω => f (Z ω)) (p.map f) ≤ totalVariationDistance
        (uniformProductMeasure.map Z) p := by
  rw [← map_map_loc l]
  exact total_variation_map_le _ _ _

theorem tv_unit_pi {Z : SampleDomain → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    totalVariationDistance (uniformProductMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ =>
        p) = totalVariationDistance (uniformProductMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := tv_map_le l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := tv_map_le (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem level_iff {Z : IntegerProcess} {z} : R.BoxLaw Z z ↔
    (∀ i, Loc (Z i)) ∧ R.AdmissibleLogWidth z ∧ R.IsInverseScaleError fun i =>
        totalVariationDistance (uniformProductMeasure.map (Z i)) (integerBoxLaw (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [tv_unit_pi (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [tv_unit_pi (l _)] using h⟩

def JointlyUniformIndependent (R : GrowthScale) (Z : IntegerProcess) (z : ℕ → ℝ) (V : τ → IntegerProcess) : Prop :=
  R.IsInverseScaleError fun i => totalVariationDistance (uniformProductMeasure.map fun ω => (Z i ω, fun β =>
      V β i ω)) ((integerBoxLaw (z i)).prod (uniformProductMeasure.map fun ω β => V β i ω))

theorem nearUniformIndep_of_level {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (hi :
    R.ApproxIndependent Z V) : JointlyUniformIndependent R Z z V := by
  refine isBigO_of_le2 (hi.add (level_iff.1 h).2.2) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
  refine (total_variation_triangle _ ((uniformProductMeasure.map (Z i)).prod (uniformProductMeasure.map fun ω β =>
      V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using total_variation_prod_le (uniformProductMeasure.map (Z i)) (integerBoxLaw (z i))
      (uniformProductMeasure.map fun ω β => V β i ω) (uniformProductMeasure.map fun ω β => V β i ω)

theorem JointlyUniformIndependent.level_and_indep_of_nearUniform {Z : IntegerProcess} {z} {V : τ →
    IntegerProcess} (h : JointlyUniformIndependent R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.AdmissibleLogWidth z) : R.BoxLaw Z z ∧ R.ApproxIndependent Z V := by
  have h₁ : R.IsInverseScaleError fun i => totalVariationDistance (uniformProductMeasure.map (Z i))
      (integerBoxLaw (z i)) := by
    refine isBigO_of_le2 h (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := tv_map_le ((l i).pair2 (PrimeCoordinates.Loc.stack fun β => l' β i)) Prod.fst
      ((integerBoxLaw (z i)).prod (uniformProductMeasure.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨level_iff.2 ⟨l, hz, h₁⟩,
    isBigO_of_le2 (IsBigO.add h h₁) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (total_variation_triangle _ ((integerBoxLaw (z i)).prod (uniformProductMeasure.map fun ω β =>
      V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [total_variation_symm (uniformProductMeasure.map (Z i))]
  simpa using total_variation_prod_le (integerBoxLaw (z i)) (uniformProductMeasure.map (Z i))
      (uniformProductMeasure.map fun ω β => V β i ω) (uniformProductMeasure.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem tv_add_shift_le {Z : SampleDomain → ℤ} {V : SampleDomain → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    totalVariationDistance (uniformProductMeasure.map fun ω => (Z ω + f (V ω),
        V ω)) ((integerBoxLaw z).prod (uniformProductMeasure.map V)) ≤
      totalVariationDistance (uniformProductMeasure.map fun ω => (Z ω, V ω)) ((integerBoxLaw z).prod
          (uniformProductMeasure.map V)) +
        (2 * |N| / Real.exp z + uniformProductMeasure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (total_variation_triangle _ _ _).trans (add_le_add
    (tv_map_le (l.pair2 l') (fun c => (c.1 + f c.2, c.2)) ((integerBoxLaw z).prod (uniformProductMeasure.map V))) ?_)
  refine (tvDist_skew_prod_le (integerBoxLaw z) (integerBoxLaw z)
      (uniformProductMeasure.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v hvNotMem => ?_).trans ?_
  · refine (tvDist_box_translate_le z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 hvNotMem).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (measurable_of_local l') MeasurableSet.of_discrete]
    rfl

theorem tv_map_fst_le {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : SampleDomain → α} {V : SampleDomain → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    totalVariationDistance (uniformProductMeasure.map fun ω => (f (Z ω), V ω)) (p'.prod (uniformProductMeasure.map V)) ≤
      totalVariationDistance (uniformProductMeasure.map fun ω => (Z ω,
          V ω)) (p.prod (uniformProductMeasure.map V)) + totalVariationDistance (p.map f) p' := by
  refine (total_variation_triangle _ _ _).trans (add_le_add (tv_map_le (l.pair2 l') (Prod.map f id)
      (p.prod (uniformProductMeasure.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using total_variation_prod_le (p.map f) p' (uniformProductMeasure.map V) (uniformProductMeasure.map V)

theorem tv_div_mod_le {W X : SampleDomain → ℤ} {V : SampleDomain → β} (locW : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) uniformProductMeasure) :
    totalVariationDistance (uniformProductMeasure.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)),
        V ω)) ((quotRemModel x Q).prod (uniformProductMeasure.map V)) ≤
      (totalVariationDistance (uniformProductMeasure.map W) (integerBoxLaw x) + 2 * Q / Real.exp x) +
        (totalVariationDistance (uniformProductMeasure.map fun ω => (X ω,
            V ω)) ((integerBoxLaw x).prod (uniformProductMeasure.map V)) + 2 * Q / Real.exp x) := by
  have := isProbabilityMeasure_uniformMod (u := Q) (by exact_mod_cast hQ)
  have hLocDiv : Loc fun ω => W ω / (Q : ℤ) := locW.comp (· / (Q : ℤ))
  have hLocModPair : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).pair2 l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) uniformProductMeasure :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := tv_map_le (hLocDiv.pair2 hLocModPair) MeasurableEquiv.prodAssoc.symm
    ((integerBoxLaw (x - Real.log Q)).prod ((uniformMod Q).prod (uniformProductMeasure.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show uniformProductMeasure.map (PrimeCoordinates.pair2 _ _) = _ from hi'.map_prod_eq_prod_map_map
      (measurable_of_local hLocDiv).aemeasurable
    (measurable_of_local hLocModPair).aemeasurable]
  refine (total_variation_prod_le _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (total_variation_triangle _ _ _).trans (add_le_add (tv_map_le locW (· / (Q : ℤ)) _) (tvDist_box_div_le x hQ))
  · exact (tv_map_fst_le l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (tvDist_box_mod_le x hQ))
end Index

theorem pair_level_of_indep {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y) (h :
    R.ApproxIndependent X fun _ : Unit => Y) :
    R.JointBoxLaw ![X, Y] ![x, y] := by
  have := (JointBoxLaw.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end AuxiliaryTheory.GrowthScaleModels.ModularEquidistribution
