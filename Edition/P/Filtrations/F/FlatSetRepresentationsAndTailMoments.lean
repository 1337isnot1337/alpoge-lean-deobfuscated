/- Reading edition
For flat Φ, equates norm2 and dist to L2 norms and, for finite ν, represents measurable
and superlevel sets so jointMeasure is the (f, g) pushforward. Proves tailSecondMoment
integral, scaling, orthogonal-sum, Lipschitz, and constant-ratio laws.
-/

module

public import P.Auxiliary.F.FiltrationFlatAndJointMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Flat
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : Filtration2 L} {A B : Set Ω} {S T : L}

theorem norm_sq_eq_integral_sq_of_rep (hx : Φ.Rep f x) : norm2 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← inner_self, Φ.inner_eq_integral_mul hx hx]
  simp only [sq]

theorem dist_sq_eq_integral_sub_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_sq_eq_norm_sq_sub_inner, norm_sq_eq_integral_sq_of_rep hx, norm_sq_eq_integral_sq_of_rep hy, Φ.inner_eq_integral_mul hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem unique2 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_sq_eq_integral_sub_sq hx hy

theorem rep_zero (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem real_univ_eq_rank (Φ : Flat L ν) : ν.real univ = mass2 L := by
  rw [← distribution_univ 0, Φ.law Φ.rep_zero, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem val_step_eq_measureReal (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← distribution_Ici, Φ.law hx, map_measureReal_apply (Φ.measurable_of_rep hx) measurableSet_Ici]

theorem integral_law_eq_integral_comp (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.marginalMeasure = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurable_of_rep hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_law_iff (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.marginalMeasure ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.measurable_of_rep hx).aemeasurable]
  rfl

structure RepSet (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurableSet : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (indicator2 S)

theorem RepSet.inner_eq_integral_mul (hS : Φ.RepSet A S) (hx : Φ.Rep f x) : pairing2 (indicator2 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.inner_eq_integral_mul hS.rep hx, ← integral_indicator hS.measurableSet]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem RepSet.val_inf_eq_measure_inter (hS : Φ.RepSet A S) (hT : Φ.RepSet B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← inner_indicator_indicator, hS.inner_eq_integral_mul hT.rep, integral_indicator_one hT.measurableSet, measureReal_restrict_apply hT.measurableSet, inter_comm]

theorem RepSet.val_eq_measure (hS : Φ.RepSet A S) : val S = ν.real A := by simpa using hS.val_inf_eq_measure_inter hS

theorem RepSet.mono (hS : Φ.RepSet A S) (hT : Φ.RepSet B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (ValuedLattice.eq_of_le_of_val_le inf_le_left (by rw [hS.val_inf_eq_measure_inter hT, inter_eq_left.2 h, hS.val_eq_measure]))

variable [IsFiniteMeasure ν]
theorem exists_repSet (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.RepSet A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [step_indicator_of_nonpos _ h₀, eq_comm]
    refine CompleteValuedLattice.eq_top_of_total_le ?_
    rw [val_step_eq_measureReal hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.real_univ_eq_rank]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [step_indicator_of_pos_le_one _ h₀ h₁]
    exact ValuedLattice.eq_of_le_of_val_le (x.anti h₁) (by rw [val_step_eq_measureReal hx, val_step_eq_measureReal hx, one h₀ h₁, one one_pos le_rfl])
  · rw [step_indicator_of_one_lt _ h₁, eq_comm]
    refine CompleteValuedLattice.eq_bot_of_val_nonpos ?_
    rw [val_step_eq_measureReal hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem RepSet.inf2 (hS : Φ.RepSet A S) (hT : Φ.RepSet B T) : Φ.RepSet (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_repSet (hS.measurableSet.inter hT.measurableSet)
  rwa [← ValuedLattice.eq_of_le_of_val_le (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.val_inf_eq_measure_inter hT, hU.val_eq_measure])]

theorem RepSet.sup2 (hS : Φ.RepSet A S) (hT : Φ.RepSet B T) : Φ.RepSet (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_repSet (hS.measurableSet.union hT.measurableSet)
  have hValuationIdentity := ValuedLattice.val_sup_add_val_inf2 S T
  rw [hS.val_inf_eq_measure_inter hT, hS.val_eq_measure, hT.val_eq_measure, ← measureReal_union_add_inter hT.measurableSet, ← hU.val_eq_measure] at hValuationIdentity
  rwa [ValuedLattice.eq_of_le_of_val_le (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem repSet_superlevel (hx : Φ.Rep f x) (a : ℝ) : Φ.RepSet (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.exists_repSet (Φ.measurable_of_rep hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (jointMeasure (indicator2 S) x) :=
    ((integrable_snd _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (jointMeasure (indicator2 S) x) := (integrable_fst _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (jointMeasure (indicator2 S) x) :=
    (integrable_fst_mul_snd _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂jointMeasure (indicator2 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), map_snd_jointMeasure,
      integral_law_eq_integral_comp hx (by fun_prop), ← integral_indicator hS.measurableSet]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂jointMeasure (indicator2 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_fst_mul_snd _ _) i₂, integral_const_mul, ← Filtration2.inner_eq_integral_mul, ← firstMoment_eq_integral_fst, firstMoment_indicator,
      hS.inner_eq_integral_mul hx, hS.val_eq_measure, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂jointMeasure (indicator2 S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [map_fst_jointMeasure, Φ.law hS.rep]
    refine (ae_map_iff (Φ.measurable_of_rep hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[jointMeasure (indicator2 S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[jointMeasure (indicator2 S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (ValuedLattice.eq_of_le_of_val_le inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, jointMeasure_Ici_prod_Ici, jointMeasure_Ici_prod_univ, step_indicator_one] at this))
  rwa [← ValuedLattice.eq_of_le_of_val_le below (by rw [val_step_eq_measureReal hx, hS.val_eq_measure])]

theorem jointMeasure_eq_map (hx : Φ.Rep f x) (hy : Φ.Rep g y) : jointMeasure x y = ν.map fun ω => (f ω, g ω) :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.measurable_of_rep hx).prodMk (Φ.measurable_of_rep hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (repSet_superlevel hx a).val_inf_eq_measure_inter (repSet_superlevel hy b)]
    rfl

theorem integral_weighted_rep_mul_eq_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ pairing2 (indicator2 (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ pairing2 (indicator2 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, pairing2 (indicator2 (y.step a)) x = 0) (hz0 : ∀ b, pairing2 (indicator2 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (hIntMul : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_mul_eq_zero_of_upper_rect (Φ.measurable_of_rep hx) int ((Φ.measurable_of_rep hy).prodMk (Φ.measurable_of_rep hz)) (fun a b => ?_) hF hIntMul
  have hRepY := repSet_superlevel hy a
  have hRepZ := repSet_superlevel hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := hz0 b
  rw [(hRepY.inf2 hRepZ).inner_eq_integral_mul hx] at h₁
  rw [(hRepY.sup2 hRepZ).inner_eq_integral_mul hx] at h₂
  rw [hRepY.inner_eq_integral_mul hx] at h₃
  rw [hRepZ.inner_eq_integral_mul hx] at h₄
  have hRestrictUnionAddInter := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) hRepZ.measurableSet
  have := congrArg (fun m => ∫ ω, f ω ∂m) hRestrictUnionAddInter
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem tailSecondMoment_eq_setIntegral (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : tailSecondMoment x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [tailSecondMoment, jointMeasure_eq_map hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.measurable_of_rep hx).prodMk (Φ.measurable_of_rep hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem tailSecondMoment_smul_left (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : tailSecondMoment (c • x) y a = c ^ 2 * tailSecondMoment x y a := by
  simp only [tailSecondMoment_eq_setIntegral (Φ.smul c hx) hy, tailSecondMoment_eq_setIntegral hx hy, mul_pow, integral_const_mul]

theorem tailSecondMoment_box_of_integral_mul_eq_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : tailSecondMoment (x ⊞₂ y) z a = tailSecondMoment x z a + tailSecondMoment y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [tailSecondMoment_eq_setIntegral (Φ.add hx hy) hz, tailSecondMoment_eq_setIntegral hx hz, tailSecondMoment_eq_setIntegral hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem abs_sqrt_tail_diff_le_dist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(tailSecondMoment x z a) - √(tailSecondMoment y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.measurable_of_rep hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(tailSecondMoment x z a) = norm2 u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.measurable_of_rep hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (normOf_nonneg u), norm_sq_eq_integral_sq_of_rep hu, tailSecondMoment_eq_setIntegral hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, hCut⟩ := cut hx
  obtain ⟨v, hv, ev⟩ := cut hy
  rw [hCut, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [dist_sq_eq_integral_sub_sq hu hv, dist_sq_eq_integral_sub_sq hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_sq_mul_of_constant_tail_ratio (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, tailSecondMoment x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_mul_eq_zero_of_upper_rect (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.measurable_of_rep hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.measurable_of_rep hy).prodMk (Φ.measurable_of_rep hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← tailSecondMoment_eq_setIntegral hx hy, hc, setIntegral_const,
      val_step_eq_measureReal hy, smul_eq_mul, sub_self]

end AuxiliaryTheory.Filtration2.Flat
