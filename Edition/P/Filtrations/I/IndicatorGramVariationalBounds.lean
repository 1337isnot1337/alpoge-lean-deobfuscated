/- Reading edition
Proves supermodularity, monotonicity, and √dist2 bounds for indicator pairings and
shows x.step a is the greatest maximizer of pairing2 (indicator2 S) x - a * val S.
Shows ∫ max (a - c) 0 for x ≤ that of x ⊞₂ y if x-step pairings with y are ≥ 0.
-/

module

public import P.Filtrations.F.FiltrationGramLayerIntegrals
public import P.Auxiliary.C.CATZeroProjectionsAndBarycentersPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inner_indicator_supermodular (x : Filtration2 L) (S T : L) :
    pairing2 (indicator2 S) x + pairing2 (indicator2 T) x ≤ pairing2 (indicator2 (S ⊔ T)) x + pairing2 (indicator2 (S ⊓ T)) x := by
  have int := fun U => integrable_centered_val_inf_step U x
  simp only [inner_indicator_eq_integral]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := ValuedLattice.val_inf_add_le_val_inf_sup (x.step a) S T
  have h₂ := ValuedLattice.val_sup_add_val_inf2 S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_indicator_eq_sqrt_dist (S T : L) : dist (indicator2 S) (indicator2 T) = √(ValuedLattice.dist2 S T) := by
  rw [← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

theorem abs_inner_indicator_sub_le (S T : L) (x : Filtration2 L) :
    |pairing2 (indicator2 S) x - pairing2 (indicator2 T) x| ≤ norm2 x * √(ValuedLattice.dist2 S T) := by
  rw [inner_comm _ x, inner_comm _ x, ← dist_indicator_eq_sqrt_dist]
  exact abs_inner_sub_le_norm_mul_dist x _ _

private theorem step_term_mono (S : L) {x y : Filtration2 L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (val_mono (inf_le_inf_left S (h a))) _

theorem inner_indicator_mono (S : L) {x y : Filtration2 L} (h : x ≤ y) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 S) y := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  exact integral_mono (integrable_centered_val_inf_step S x) (integrable_centered_val_inf_step S y) (step_term_mono S h)

theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  rw [← inner_indicator_top, ← inner_indicator_top, inner_indicator_eq_integral, inner_indicator_eq_integral] at hm
  have ae := ae_eq_of_ae_le_integral_ge (integrable_centered_val_inf_step ⊤ x) (integrable_centered_val_inf_step ⊤ y)
    (.of_forall (step_term_mono ⊤ h)) hm
  refine ext_of_dense (Measure.dense_of_ae ae) fun a ha => ValuedLattice.eq_of_le_of_val_le (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem step_zero_greatest_gram_maximizer (x : Filtration2 L) (S : L) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 (x.step 0)) x ∧
    (pairing2 (indicator2 (x.step 0)) x ≤ pairing2 (indicator2 S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_centered_val_inf_step U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (val_mono inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (val_mono inf_le_right) _
  simp only [inner_indicator_eq_integral]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := ae_eq_of_ae_le_integral_ge (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (ValuedLattice.le_of_rel_nonpos (by rw [ValuedLattice.rel]; linarith)).trans (x.anti hbc.le)

theorem step_greatest_maximizer (x : Filtration2 L) (a : ℝ) (S : L) :
    pairing2 (indicator2 S) x - a * val S ≤ pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ∧
    (pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ≤ pairing2 (indicator2 S) x - a * val S → S ≤ x.step a) := by
  simpa only [inner_translate_right, firstMoment_indicator, step_translate, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    step_zero_greatest_gram_maximizer (x.translate2 (-a)) S

theorem integral_pos_part_le_box {x y : Filtration2 L} (h : ∀ a, 0 ≤ pairing2 (indicator2 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.marginalMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).marginalMeasure := by
  have hPosPartIntegrable : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointMeasure x y) :=
    ((integrable_fst x y).sub (integrable_const c)).pos_part
  have hTruncIntegrable : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have hSumPosPartIntegrable : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (jointMeasure x y) :=
    (((integrable_fst x y).add (integrable_snd x y)).sub (integrable_const c)).pos_part
  rw [distribution_box, ← map_fst_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [inner_indicator_step_eq_integral, ← integral_add hPosPartIntegrable hTruncIntegrable]
  refine integral_mono (hPosPartIntegrable.add hTruncIntegrable) hSumPosPartIntegrable fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end AuxiliaryTheory.Filtration2.FiltrationGeometry
