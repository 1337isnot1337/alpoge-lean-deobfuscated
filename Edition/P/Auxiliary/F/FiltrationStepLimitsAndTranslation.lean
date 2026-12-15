/- Reading edition
Develops limit and order lemmas for real-indexed filtrations. Step values pass to limits,
extended group laws are determined by step valuations, scaling and truncation are
monotone, and translation is Lipschitz and continuous.
-/

module

public import P.Auxiliary.C.ClosedBoundedSublattices
public import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem val_step_le_shift_add_dist (x y : Filtration2 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (sq_mul_rel_le_dist_sq x y a hr)
  have := val_mono (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_dist_sq_div_lt {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem val_step_le_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Filtration2 L}
    {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := exists_lt_val_step_lt_add y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_dist_sq_div_lt hx r (ε := ε / 3) (by positivity)).and
    (eventually_dist_sq_div_lt hy r (ε := ε / 3) (by positivity))).exists
  have e1 := val_step_le_shift_add_dist x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), val_step_le_shift_add_dist (y n) y₀ (a - r) hr]

private local instance isFiniteMeasure_jointMeasure_self (x : Filtration2 L) : IsFiniteMeasure (jointMeasure x x) :=
  (exists_joint_measure x x).choose_spec.1

private local instance isFiniteMeasure_extendedGroupLaw (x : Filtration2 L) : IsFiniteMeasure x.extendedGroupLaw := by
  unfold extendedGroupLaw
  infer_instance

private theorem extendedGroupLaw_real_Ici (x : Filtration2 L) (a : ℝ) : x.extendedGroupLaw.real (Set.Ici a) = val (x.step a) := by
  have h1 : (jointMeasure x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (exists_joint_measure x x).choose_spec.2 a a
  rw [extendedGroupLaw, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, jointMeasure_Ici_prod_Iio, rel, add_sub_cancel]

theorem extendedGroupLaw_eq_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Filtration2 L}
    {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.extendedGroupLaw = y₀.extendedGroupLaw := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, extendedGroupLaw_real_Ici, extendedGroupLaw_real_Ici,
    le_antisymm (val_step_le_of_tendsto hx hy (fun n b => (h n b).le) a)
      (val_step_le_of_tendsto hy hx (fun n b => (h n b).ge) a)]

theorem smul_mono2 (t : ℝ≥0) {x y : Filtration2 L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [smul_step_of_ne_zero ht] using h _

theorem truncate_mono (A : ℝ≥0) {x y : Filtration2 L} (h : x ≤ y) : x.truncate2 A ≤ y.truncate2 A := by
  intro a
  rw [step_truncate, step_truncate]
  split_ifs <;> simp [h a]

theorem smul_translate {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (c : ℝ) :
    t • x.translate2 c = (t • x).translate2 (t * c) := by
  refine Filtration2.ext (funext fun a => ?_)
  simp [smul_step_of_ne_zero ht, sub_div, ht]

private theorem dist_translate_le2 (x : Filtration2 L) (c d : ℝ) :
    dist (x.translate2 c) (x.translate2 d) ≤ |c - d| * √(mass2 L) := by
  apply dist_le_of_le_translate (abs_nonneg _) <;> intro a <;> simp only [step_translate] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem tendsto_translate {α : Type*} {l : Filter α} {x : α → Filtration2 L} {c : α → ℝ} {x₀ : Filtration2 L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).translate2 (c n)) l (𝓝 (x₀.translate2 c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.translate2 (c n)) _).trans
    (add_le_add (dist_translate_translate (x n) x₀ (c n)).le (dist_translate_le2 x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(mass2 L)))

end Filtration2
end AuxiliaryTheory
