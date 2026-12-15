/- Reading edition
Proves supermodularity and Lipschitz bounds of indicator pairings in the lattice element,
monotonicity in the filtration, and that the step at level a maximizes the pairing minus a
times valuation.
-/

module

public import P.Filtrations.G.GramPairingLayerCakeFormula
public import P.Auxiliary.C.CatZeroProjectionProperties

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inner_indicator_supermodular (x : Filtration2 L) (S T : L) :
    pairing2 (indicator2 S) x + pairing2 (indicator2 T) x ≤ pairing2 (indicator2 (S ⊔ T)) x + pairing2 (indicator2 (S ⊓ T)) x := by
  have i := fun U : L => integrable_centered_val_inf_step U x
  simp only [inner_indicator_eq_integral]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := ValuedLattice.val_inf_add_le_val_inf_sup (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [ValuedLattice.val_sup_add_val_inf2 (L := L) S T]

theorem dist_indicator_eq_sqrt_dist (S T : L) : dist (indicator2 S) (indicator2 T) = √(ValuedLattice.dist2 S T) := by
  rw [← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

theorem abs_inner_indicator_sub_le (S T : L) (x : Filtration2 L) :
    |pairing2 (indicator2 S) x - pairing2 (indicator2 T) x| ≤ norm2 x * √(ValuedLattice.dist2 S T) := by
  rw [inner_comm (indicator2 S), inner_comm (indicator2 T), ← dist_indicator_eq_sqrt_dist]
  exact abs_inner_sub_le_norm_mul_dist x _ _

theorem inner_indicator_mono (S : L) {x y : Filtration2 L} (h : x ≤ y) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 S) y := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  exact integral_mono (integrable_centered_val_inf_step S x) (integrable_centered_val_inf_step S y) fun a =>
    sub_le_sub_right (ValuedLattice.val_mono3 (inf_le_inf_left S (h a))) _

theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.mean2 ≤ x.mean2) : x = y := by
  have key := ae_eq_of_ae_le_integral_ge (integrable_centered_val_inf_step ⊤ x) (integrable_centered_val_inf_step ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (ValuedLattice.val_mono3 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← inner_indicator_eq_integral, ← inner_indicator_eq_integral, inner_indicator_top, inner_indicator_top])
  exact Filtration2.ext (funext fun a => ValuedLattice.eq_of_le_of_val_le (h a) (eq_of_ae_eq_of_tendsto_left
    (key.mono fun a ha => by simpa using ha) (tendsto_val_step_left x a)
    (tendsto_val_step_left y a)).ge)

private theorem gram_indicator_le_step_zero (x : Filtration2 L) (S : L) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 (x.step 0)) x ∧
    (pairing2 (indicator2 (x.step 0)) x ≤ pairing2 (indicator2 S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), ValuedLattice.val_mono3 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), ValuedLattice.val_mono3 inf_le_right]
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  refine ⟨integral_mono (integrable_centered_val_inf_step _ x) (integrable_centered_val_inf_step _ x) hle,
    fun h => ?_⟩
  have hae := ae_eq_of_ae_le_integral_ge (integrable_centered_val_inf_step S x) (integrable_centered_val_inf_step _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (ValuedLattice.eq_of_le_of_val_le inf_le_left (le_of_ae_le_of_tendsto_left
    (hae.mono fun b hb hOrder => by simpa [hOrder.le, inf_eq_left.2 (x.anti hOrder.le)] using hb.ge)
    tendsto_const_nhds (tendsto_val_inf_step_left S x 0)))

theorem step_greatest_maximizer (x : Filtration2 L) (a : ℝ) (S : L) :
    pairing2 (indicator2 S) x - a * val S ≤ pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ∧
    (pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ≤ pairing2 (indicator2 S) x - a * val S → S ≤ x.step a) := by
  simpa [inner_translate_right, degree_indicator, sub_eq_add_neg] using gram_indicator_le_step_zero (x.translate2 (-a)) S

theorem integral_pos_part_le_box {x y : Filtration2 L} (h : ∀ a, 0 ≤ pairing2 (indicator2 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.extendedGroupLaw ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).extendedGroupLaw := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [distribution_box, ← map_fst_jointMeasure x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have hPosPartIntegrable : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointMeasure x y) :=
    ((integrable_fst x y).sub (integrable_const c)).pos_part
  have hTruncIntegrable : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    (integrable_snd x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂jointMeasure x y
      ≤ ∫ p, max (p.1 - c) 0 ∂jointMeasure x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂jointMeasure x y :=
        le_add_of_nonneg_right (by rw [← inner_indicator_step_eq_integral]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂jointMeasure x y :=
        (integral_add hPosPartIntegrable hTruncIntegrable).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂jointMeasure x y := integral_mono (hPosPartIntegrable.add hTruncIntegrable)
        (((integrable_fst x y).add (integrable_snd x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end AuxiliaryTheory.Filtration2.FiltrationGeometry
