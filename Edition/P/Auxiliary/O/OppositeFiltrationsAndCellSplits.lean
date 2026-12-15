/- Reading edition
Studies opposite pairs of filtrations, proving cell-split subobjects are closed under
joins, meets, finite suprema and scaling, translations preserve oppositeness, and
filtration distances are bounded using step distances.
-/

module

public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {x x' n n' y : Filtration2 L} {S T : L}

private theorem dist_eq_rel_add_rel (a b : L) : dist2 a b = rel a b + rel b a := by
  have := ValuedLattice.val_sup_add_val_inf2 a b
  simp only [ValuedLattice.dist2, ValuedLattice.rel, inf_comm b a]; linarith

theorem IsOpposite.compatible_pairs_swap (hx : IsOpposite x x') (hn : IsOpposite n n') (h : CancelsOnSteps n n' x) (h' : CancelsOnSteps n n' x') :
    CancelsOnSteps x x' n ∧ CancelsOnSteps x x' n' := by
  constructor <;> refine (hx.compatible_iff_inner_add_eq_zero _).2 ?_ <;> linarith [(hn.compatible_iff_inner_add_eq_zero x).1 h,
    (hn.compatible_iff_inner_add_eq_zero x').1 h', hx.inner_add_inner_nonpos n, hx.inner_add_inner_nonpos n', inner_comm x n, inner_comm x n', inner_comm x' n,
    inner_comm x' n']

theorem IsOpposite.isCellSplit_sup_inf (h : IsOpposite x x') (hS : IsCellSplit x x' S) (hT : IsCellSplit x x' T) :
    IsCellSplit x x' (S ⊔ T) ∧ IsCellSplit x x' (S ⊓ T) :=
  ⟨h.compatible_elements_closed.2.2.1 hS hT, h.compatible_elements_closed.2.2.2.1 hS hT⟩

theorem isCellSplit_bot (x x' : Filtration2 L) : IsCellSplit x x' ⊥ := by
  simp [IsCellSplit, indicator_bot]

theorem IsOpposite.degree_add_eq_zero (h : IsOpposite x x') : x.mean2 + x'.mean2 = 0 := by
  rw [h.mean2]; ring

theorem IsOpposite.isCellSplit_top (h : IsOpposite x x') : IsCellSplit x x' ⊤ := h.compatible_elements_closed.2.1

theorem IsOpposite.isCellSplit_finset_sup (h : IsOpposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, IsCellSplit x x' (A j)) : IsCellSplit x x' (s.sup A) :=
  Finset.sup_induction (isCellSplit_bot x x')
    (fun _ ha _ hb => h.compatible_elements_closed.2.2.1 ha hb) hA

theorem IsCellSplit.smul (h : IsCellSplit x x' S) (c : ℝ≥0) : IsCellSplit (c • x) (c • x') S := by
  simp_all [IsCellSplit, inner_smul_right2, ← mul_add]

theorem IsOpposite.eq_of_compatible_opposite (h : IsOpposite x x') (h' : IsOpposite x y) (hy : CancelsOnSteps x x' y) : y = x' :=
  h.field_point_ext_of_base_change hy h.compatible_right
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem IsOpposite.step_inf (h : IsOpposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.isCompl_step_iSup_gt a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem opposite_of_disjoint_steps (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.mean2 + x'.mean2) : IsOpposite x x' := by
  refine box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by rwa [first_moment_eq_zero2])
  rw [zero_step]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem IsOpposite.translate2 (h : IsOpposite x x') (c : ℝ) : IsOpposite (x.translate2 c) (x'.translate2 (-c)) := by
  refine opposite_of_disjoint_steps (fun a b hab => ?_) ?_
  · simp only [step_translate, sub_neg_eq_add]; exact h.step_inf (by linarith)
  · rw [degree_translate, degree_translate]; linarith [h.degree_add_eq_zero]

theorem IsOpposite.dist_eq2 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : CancelsOnSteps n n' x') (h' : CancelsOnSteps x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner x' n', dist_sq_eq_norm_sq_sub_inner x n, (norm_inner_dist_of_box_eq_zero hx).1,
    (norm_inner_dist_of_box_eq_zero hn).1]
  linarith [(hn.compatible_iff_inner_add_eq_zero x').1 h, (hx.compatible_iff_inner_add_eq_zero n).1 h', inner_comm x' n, inner_comm n x]

theorem truncate_smul {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : Filtration2 L) :
    (c • x).truncate2 (c * A) = c • x.truncate2 A := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [step_truncate, smul_step_of_ne_zero hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem integral_abs_sub_eq_integral_stepDist (x y : Filtration2 L) :
    ∫ p, |p.1 - p.2| ∂jointMeasure x y = ∫ a, dist2 (x.step a) (y.step a) := by
  have hyx := integral_pos_sub_eq_integral_rel y x
  rw [jointMeasure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, dist_eq_rel_add_rel]
  rw [integral_add (integrable_rel_step x y) (integrable_rel_step y x), ← integral_pos_sub_eq_integral_rel,
    ← hyx]
  exact integral_add ((integrable_fst x y).sub (integrable_snd x y)).pos_part
    ((integrable_snd x y).sub (integrable_fst x y)).pos_part

theorem dist_le_of_bounded_step_dist {R η : ℝ} (hR : 0 ≤ R) (hx : SupportedIn x R) (hy : SupportedIn y R)
    (h : ∀ a, dist2 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (valDist_nonneg _ _).trans (h 0)
  have hZeroOutsideIoc : ∀ a, a ∉ Ioc (-R) R → dist2 (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, ValuedLattice.dist2]
    · simp [hx.high a h, hy.high a h, ValuedLattice.dist2]
  have hI : ∫ a, dist2 (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZeroOutsideIoc]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (valDist_nonneg _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := integral_abs_sub_eq_integral_stepDist x y ▸ (dist_sq_and_norm_sq_sub_le hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem dist_le_truncation_errors {η : ℝ} (h : ∀ a, dist2 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.truncate2 A) + dist y (y.truncate2 A) + 2 * A * √η := by
  have hc : dist (x.truncate2 A) (y.truncate2 A) ≤ 2 * A * √η := by
    refine dist_le_of_bounded_step_dist A.2 (truncate_supportedIn x A) (truncate_supportedIn y A) (fun a => ?_)
    rw [step_truncate, step_truncate]
    split_ifs <;> first | exact h a | simpa [ValuedLattice.dist2] using (valDist_nonneg _ _).trans (h 0)
  linarith [dist_triangle4 x (x.truncate2 A) (y.truncate2 A) y, dist_comm (y.truncate2 A) y]

theorem dist_truncate_eq_of_measure_eq {L' : Type*} [CompleteValuedLattice L'] {y : Filtration2 L'} (h : x.extendedGroupLaw = y.extendedGroupLaw) (A : ℝ≥0) :
    dist x (x.truncate2 A) = dist y (y.truncate2 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq, dist_truncate_sq, h]

private theorem continuous_gram_left (w : Filtration2 L) : Continuous fun z : Filtration2 L => pairing2 z w := by
  simp only [MetricCone.pairing2, MetricCone.norm2]
  fun_prop

private theorem eq_zero_of_ae_zero_of_tendsto_left {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra hNonzero
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne hNonzero)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem inner_map_step_eq {V : Filtration2 L}
    (h : pairing2 (map2 f hWitness ht V) (map2 f hWitness ht y) ≤ pairing2 V y) (a : ℝ) :
    pairing2 (indicator2 (f (V.step a))) (map2 f hWitness ht y) = pairing2 (indicator2 (V.step a)) y := by
  set g : ℝ → ℝ := fun b => pairing2 (indicator2 (f (V.step b))) (map2 f hWitness ht y) - pairing2 (indicator2 (V.step b)) y
  have hGNonneg : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [map_indicator] using (inner_le_map_and_norm_map f hWitness ht (indicator2 (V.step b)) y).1)
  have hA := integrable_centered_inner_step (map2 f hWitness ht V) (map2 f hWitness ht y)
  have hB := integrable_centered_inner_step V y
  have hGIntegrable : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, step_map, degree_map2])
  have hGAeZero : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg hGNonneg hGIntegrable).1 (le_antisymm ?_ (integral_nonneg hGNonneg))
    have := sub_nonpos.2 h
    rw [inner_eq_integral_centered_step (map2 f hWitness ht V), inner_eq_integral_centered_step V y, ← integral_sub hA hB] at this
    simpa [g, step_map, degree_map2] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, step_map, g] using
      (((continuous_gram_left _).tendsto _).comp (tendsto_indicator_step_left (map2 f hWitness ht V) a)).sub
        (((continuous_gram_left y).tendsto _).comp (tendsto_indicator_step_left V a))
  exact sub_eq_zero.1 (eq_zero_of_ae_zero_of_tendsto_left hGAeZero gc)

theorem inner_map_eq_of_steps_subset {V : Filtration2 L}
    (h : pairing2 (map2 f hWitness ht V) (map2 f hWitness ht y) ≤ pairing2 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) = pairing2 x y := by
  rw [inner_eq_integral_centered_step (map2 f hWitness ht x), inner_eq_integral_centered_step x y]
  simp only [step_map, degree_map2]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, inner_indicator_top, degree_map2]
  · simp [e, map_bot_of_val_eq f hWitness, indicator_bot]
  · rw [e]; exact inner_map_step_eq f hWitness ht h b
end Map

end Filtration2
end AuxiliaryTheory
