/- Reading edition
Shows how reusing filtration steps preserves cancellation, proves uniqueness and distance
identities for compatible opposites, and studies their behavior under dimension-preserving
maps.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Truncation2
open MetricCone CompleteCATZeroSpace

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def UsesStepsOf2 (z b : Filtration2 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem truncate_usesStepsOf (A : ℝ≥0) (x : Filtration2 L) : UsesStepsOf2 (x.truncate2 A) x := by
  intro a; rw [Filtration2.step_truncate]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem UsesStepsOf2.eval_pairing_cancels {z b n n' : Filtration2 L} (h : UsesStepsOf2 z b) (hn : Filtration2.IsOpposite n n')
    (hb : Filtration2.CancelsOnSteps n n' b) : Filtration2.CancelsOnSteps n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.compatible_elements_closed
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem isCellSplit_of_comparable_steps {z z' : Filtration2 L} (h : Filtration2.IsOpposite z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : Filtration2.IsCellSplit z z' A := by
  refine (h.isCellSplit_iff A).2 fun a ha => ?_
  have c := h.isCompl_step_of_no_atom ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le l inf_le_left) ?_).symm
  have m₁ := ValuedLattice.val_sup_add_val_inf2 (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, CompleteValuedLattice.val_bot] at m₁
  have m₂ := ValuedLattice.val_sup_add_val_inf2 (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, CompleteValuedLattice.val_bot] at m₂
  linarith [ValuedLattice.val_sup_add_val_inf2 A (z'.step (-a)), ValuedLattice.val_mono (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem box_step_bounds_of_bounded {x : Filtration2 L} {B : ℝ} (hx : Filtration2.SupportedIn x B) (y : Filtration2 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, Filtration2.sum_step_le (z := y.translate2 B) (fun a b => ?_) s⟩
  · have e := Filtration2.inf_step_le_box_step_add x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [Filtration2.step_translate]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem opposite_unique_of_cancelsOnSteps {z z' w : Filtration2 L} (h : Filtration2.IsOpposite z z') (hw : Filtration2.IsOpposite z w) (hk : Filtration2.CancelsOnSteps z z' w) :
    w = z' := h.field_point_ext_of_base_change hk h.compatible_right (Eq.trans hw.symm (Eq.symm h.symm))

theorem dist_opposites_eq_of_cancels {b b' z z' : Filtration2 L} (hb : Filtration2.IsOpposite b b') (hz : Filtration2.IsOpposite z z') (h : Filtration2.CancelsOnSteps b b' z')
    (h' : Filtration2.CancelsOnSteps z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.compatible_iff_inner_add_eq_zero z').1 h; have e₂ := (hz.compatible_iff_inner_add_eq_zero b).1 h'
  obtain ⟨n₁, -, -⟩ := norm_inner_dist_of_box_eq_zero hb; obtain ⟨n₂, -, -⟩ := norm_inner_dist_of_box_eq_zero hz
  simp only [pairing2, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem truncate_smul2 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : Filtration2 L) :
    (k • x).truncate2 (k * A) = k • x.truncate2 A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine Filtration2.ext (funext fun a => ?_)
  simp only [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

theorem UsesStepsOf2.inner_toFiltration_cell (d : FiniteRankModel.DimensionPreservingMap M N) {x b z : M.F} (h : UsesStepsOf2 z b)
    (hx : pairing2 (d.toFiltration3 x) (d.toFiltration3 b) ≤ pairing2 x b) : pairing2 (d.toFiltration3 x) (d.toFiltration3 z) = pairing2 x z := by
  have l := Filtration2.joint_measure_map_of_inner_le _ _ _ hx
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, Filtration2.jointMeasure_unique x z (μ := Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 z)) fun s t => ?_]
  simp only [Filtration2.jointMeasure_Ici_prod_Ici, FiniteRankModel.DimensionPreservingMap.toFiltration_step]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.graph_subgroup_top_eq, inf_top_eq]; exact d.rank_split_eq Unit _
  · simp only [d.split_bot, inf_bot_eq, CompleteValuedLattice.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [Filtration2.jointMeasure_Ici_prod_Ici] at this; exact this

theorem UsesStepsOf2.pushforward2 (d : FiniteRankModel.DimensionPreservingMap M N) {b z : M.F} (h : UsesStepsOf2 z b) :
    UsesStepsOf2 (d.toFiltration3 z) (d.toFiltration3 b) := by
  intro a; simp only [FiniteRankModel.DimensionPreservingMap.toFiltration_step]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.graph_subgroup_top_eq Unit), .inr (.inl d.split_bot), .inr (.inr ⟨t, rfl⟩)]

theorem isOpposite_of_eventually_isOpposite (d : FiniteRankModel.DimensionPreservingMap M N) {x x' : M.F} (h : Filtration2.IsOpposite x x')
    (e : pairing2 (d.toFiltration3 x) (d.toFiltration3 x') ≤ pairing2 x x') : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x') := by
  rw [Filtration2.IsOpposite, ← toFiltration_box_of_gram_le d e, h, d.transfer_zero]

section DimensionComparison2
variable {c : FiniteRankModel.DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : FiniteRankModel.AsymptoticCompatibility c V V')
include h

theorem opposite_cancels_map {x x' : M.F} (ho : Filtration2.IsOpposite x x') (hk : Filtration2.CancelsOnSteps x x' V) :
    Filtration2.IsOpposite (c.toFiltration3 x) (c.toFiltration3 x') ∧ Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') (c.toFiltration3 V) ∧
      Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') V' := by
  have o : Filtration2.IsOpposite (c.toFiltration3 x) (c.toFiltration3 x') := c.transfer_equiv_of_dist_eq ho (h.preserves_pairing_of_additivity (by
    rw [show x ⊞₂ x' = 0 from ho, inner_zero_right2, (ho.compatible_iff_inner_add_eq_zero V).1 hk]))
  have k := (map_cancellation_and_gram c o hk).1
  have e₁ := (h.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x); have e₂ := (h.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x')
  have e₃ := (o.compatible_iff_inner_add_eq_zero _).1 k
  refine ⟨o, k, (o.compatible_iff_inner_add_eq_zero _).2 ?_⟩
  rw [inner_comm (c.toFiltration3 V), inner_comm (c.toFiltration3 V)] at e₃; rw [inner_comm V', inner_comm V']; linarith

theorem map_opposite_eq_target {W : M.F} (ho : Filtration2.IsOpposite V W) : c.toFiltration3 W = V' :=
  opposite_unique_of_cancelsOnSteps h.of_equiv2 (opposite_cancels_map h ho ho.compatible_left).1 (h.eval_pairing_cancels W)
end DimensionComparison2

end AuxiliaryTheory.PrimeCoordinates.Truncation2
