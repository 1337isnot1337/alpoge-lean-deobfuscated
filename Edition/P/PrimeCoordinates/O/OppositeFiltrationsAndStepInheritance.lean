/- Reading edition
Defines UsesStepsOf2, proves step inheritance for truncation, opposite uniqueness and
distance equality under CancelsOnSteps, and shows DimensionPreservingMap preserves
pairings and opposites given a pairing inequality or AsymptoticCompatibility.
-/

module

public import P.PrimeCoordinates.E.EquivariantDimensionMapsAndFiltrations
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
open MetricCone CompleteCATZeroSpace

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def UsesStepsOf2 (z b : Filtration2 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem truncate_usesStepsOf (A : ℝ≥0) (x : Filtration2 L) : UsesStepsOf2 (x.truncate2 A) x := fun a => by
  rw [Filtration2.step_truncate]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem UsesStepsOf2.cancelsOnSteps {z b n n' : Filtration2 L} (h : UsesStepsOf2 z b) (hn : Filtration2.IsOpposite n n') (hb : Filtration2.CancelsOnSteps n n' b) :
    Filtration2.CancelsOnSteps n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.compatible_elements_closed.2.1, hn.compatible_elements_closed.1, hb t]

theorem isCellSplit_of_comparable_steps {z z' : Filtration2 L} (h : Filtration2.IsOpposite z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : Filtration2.IsCellSplit z z' A := by
  refine (h.isCellSplit_iff A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.isCompl_step_of_no_atom ha).sup_eq_top, top_inf_eq]

theorem box_step_bounds_of_bounded {x : Filtration2 L} {B : ℝ} (hx : Filtration2.SupportedIn x B) (y : Filtration2 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := Filtration2.inf_step_le_box_step_add x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine Filtration2.sum_step_le (z := y.translate2 B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem opposite_unique_of_cancelsOnSteps {z z' w : Filtration2 L} (h : Filtration2.IsOpposite z z') (hw : Filtration2.IsOpposite z w) (hk : Filtration2.CancelsOnSteps z z' w) : w = z' :=
  h.box_right_cancel hk h.compatible_right ((box_comm _ _).trans (hw.trans ((box_comm _ _).trans h).symm))

theorem dist_opposites_eq_of_cancels {b b' z z' : Filtration2 L} (hb : Filtration2.IsOpposite b b') (hz : Filtration2.IsOpposite z z') (h : Filtration2.CancelsOnSteps b b' z')
    (h' : Filtration2.CancelsOnSteps z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.compatible_iff_inner_add_eq_zero _).1 h
  have h₂ := (hz.compatible_iff_inner_add_eq_zero _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, (norm_inner_dist_of_box_eq_zero hb).1, (norm_inner_dist_of_box_eq_zero hz).1, inner_comm z b]
  rw [inner_comm b z'] at h₂
  linarith

theorem truncate_smul2 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : Filtration2 L) : (k • x).truncate2 (k * A) = k • x.truncate2 A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [Filtration2.smul_step_of_ne_zero hk, Filtration2.step_truncate, Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

theorem UsesStepsOf2.inner_toFiltration_cell (d : FiniteRankModel.DimensionPreservingMap M N) {x b z : M.F} (h : UsesStepsOf2 z b)
    (hx : pairing2 (d.toFiltration3 x) (d.toFiltration3 b) ≤ pairing2 x b) : pairing2 (d.toFiltration3 x) (d.toFiltration3 z) = pairing2 x z := by
  have law : Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 b) = Filtration2.jointMeasure x b := Filtration2.joint_measure_map_of_inner_le _ _ _ hx
  have hJointMeasureEq : Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 z) = Filtration2.jointMeasure x z := Filtration2.jointMeasure_unique _ _ fun s t => by
    rw [Filtration2.jointMeasure_Ici_prod_Ici, d.toFiltration_step, d.toFiltration_step]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.split_top, inf_top_eq, inf_top_eq]
      exact (d.rank_split_eq Unit _).symm
    · rw [d.split_bot, inf_bot_eq, inf_bot_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
    · rw [← Filtration2.jointMeasure_Ici_prod_Ici, ← law, Filtration2.jointMeasure_Ici_prod_Ici, d.toFiltration_step, d.toFiltration_step]
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, hJointMeasureEq]

theorem UsesStepsOf2.pushforward2 (d : FiniteRankModel.DimensionPreservingMap M N) {b z : M.F} (h : UsesStepsOf2 z b) : UsesStepsOf2 (d.toFiltration3 z) (d.toFiltration3 b) := fun a => by
  rw [d.toFiltration_step]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.split_top Unit), .inr (.inl d.split_bot), .inr (.inr ⟨r, rfl⟩)]

theorem isOpposite_toFiltration_of_pairing_le (d : FiniteRankModel.DimensionPreservingMap M N) {x x' : M.F} (h : Filtration2.IsOpposite x x') (e : pairing2 (d.toFiltration3 x) (d.toFiltration3 x') ≤ pairing2 x x') :
    Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x') :=
  box_eq_zero_of_norm_eq_inner_le (by rw [d.normOf_transfer, d.normOf_transfer, (norm_inner_dist_of_box_eq_zero h).1]) (by rw [d.normOf_transfer, ← (norm_inner_dist_of_box_eq_zero h).2.1]; exact e)

section UsesStepsOf
variable {c : FiniteRankModel.DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : FiniteRankModel.AsymptoticCompatibility c V V')
include h

theorem opposite_cancels_map {x x' : M.F} (ho : Filtration2.IsOpposite x x') (hk : Filtration2.CancelsOnSteps x x' V) : Filtration2.IsOpposite (c.toFiltration3 x) (c.toFiltration3 x') ∧
    Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') (c.toFiltration3 V) ∧ Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have of_equiv2 : Filtration2.IsOpposite (c.toFiltration3 x) (c.toFiltration3 x') :=
    c.transfer_isOpposite_of_dist_eq ho (h.preserves_dist_of_additivity (by rw [zero, inner_zero_right2, (ho.compatible_iff_inner_add_eq_zero _).1 hk]))
  have hCancelsMap := (map_cancellation_and_gram c of_equiv2 hk).1
  refine ⟨of_equiv2, hCancelsMap, (of_equiv2.compatible_iff_inner_add_eq_zero _).2 ?_⟩
  have h₁ := (h.isOpposite.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x)
  have h₂ := (h.isOpposite.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x')
  have h₃ := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 hCancelsMap
  rw [inner_comm V', inner_comm V']
  rw [inner_comm (c.toFiltration3 V), inner_comm (c.toFiltration3 V)] at h₃
  linarith

theorem map_opposite_eq_target {W : M.F} (ho : Filtration2.IsOpposite V W) : c.toFiltration3 W = V' :=
  opposite_unique_of_cancelsOnSteps h.isOpposite (opposite_cancels_map h ho ho.compatible_left).1 (h.eval_pairing_cancels W)
end UsesStepsOf

end AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
