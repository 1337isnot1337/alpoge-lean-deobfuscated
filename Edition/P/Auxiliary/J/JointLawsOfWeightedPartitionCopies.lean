/- Reading edition
Shows that weighted sums of distinct copies of adapted partition paths have joint laws
obtained by summing independent weighted samples.
-/

module
public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem isProbability_jointMeasure (hm : mass2 L = 1) (x y : Filtration2 L) : IsProbabilityMeasure (jointMeasure x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), jointMeasure_univ, hm, ENNReal.ofReal_one]⟩

theorem jointMeasure_smul {t : ℝ≥0} (ht : t ≠ 0) (x y : Filtration2 L) :
    jointMeasure (t • x) (t • y) = (jointMeasure x y).map fun z => (t : ℝ) • z := by
  rw [smul_eq_actOn, smul_eq_actOn, jointMeasure_scale]
  rfl

theorem jointMeasure_zero (hm : mass2 L = 1) : jointMeasure (0 : Filtration2 L) 0 = Measure.dirac 0 :=
  jointMeasure_unique _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step, zero_step]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, CompleteValuedLattice.val_bot]
end Filtration2

private theorem disjoint_image_copyIndex {c c' : ℕ} (h : c ≠ c') (I : Finset CoordSlot) :
    Disjoint (I.image (CoordSlot.copyIndex c)) (I.image (CoordSlot.copyIndex c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (CoordSlot.copyIndex_inj e).1.symm

namespace LimitConstruction
variable (P : LimitConstruction) {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

instance (x x' : PartitionPath CoordSlot) : IsProbabilityMeasure (Filtration2.jointMeasure (P.F x) (P.F x')) :=
  Filtration2.isProbability_jointMeasure (L := P.M.Sub Unit) P.rep.mass _ _

theorem jointMeasure_move (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (g : finiteRenamingGroup CoordSlot) :
    Filtration2.jointMeasure (P.F (x.move g.1)) (P.F (x'.move g.1)) = Filtration2.jointMeasure (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.exists_lifted_group_action chainClosure_reachable P.model P.gen
  refine Filtration2.jointMeasure_unique _ _ fun s t => ?_
  rw [Filtration2.jointMeasure_Ici_prod_Ici, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem jointMeasure_copy_scale (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    Filtration2.jointMeasure (P.F ((x.copyFiltration c).scale_transfer_props w)) (P.F ((x'.copyFiltration c).scale_transfer_props w)) =
      (Filtration2.jointMeasure (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have scale_eq_smul : ∀ y : PartitionPath CoordSlot, y.Adapted2 I → P.F ((y.copyFiltration c).scale_transfer_props w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.scale_eq_smul chainClosure_reachable P.model (chainClosure_reachable.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [scale_eq_smul x hx, scale_eq_smul x' hx', Filtration2.jointMeasure_smul ne, P.jointMeasure_move ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem jointMeasure_add_disjoint {I' : Finset CoordSlot} {y y' : PartitionPath CoordSlot} (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) (hy : y.Adapted2 I')
    (hy' : y'.Adapted2 I') (hd : Disjoint I I') : Filtration2.jointMeasure (P.F (x.add y)) (P.F (x'.add y')) =
      ((Filtration2.jointMeasure (P.F x) (P.F x')).prod (Filtration2.jointMeasure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : PartitionPath CoordSlot} {A : Finset CoordSlot}, z.Adapted2 A → ∀ a,
      (P.F z).step a ∈ {S | SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 P.F A) Unit S} :=
    fun hz a => SubmoduleModel.Generated.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact FiniteRankModel.Indep.distribution_sum_eq_convolution (P.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem jointMeasure_sum_right (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    Filtration2.jointMeasure (P.F (PartitionPath.sum2 s fun k => (x.copyFiltration (c k)).scale_transfer_props (w k)))
        (P.F (PartitionPath.sum2 s fun k => (x'.copyFiltration (c k)).scale_transfer_props (w k))) =
      (Measure.pi fun _ : J => Filtration2.jointMeasure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : PartitionPath CoordSlot}, z.Adapted2 I → ∀ t : Finset J,
      (PartitionPath.sum2 t fun k => (z.copyFiltration (c k)).scale_transfer_props (w k)).Adapted2 (t.biUnion fun k => I.image (CoordSlot.copyIndex (c k))) :=
    fun hz t => PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => (hz.copyFiltration _).scale_transfer_props (hw k))
      fun k _ k' _ hk => disjoint_image_copyIndex (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [PartitionPath.sum_empty2, PartitionPath.sum_empty2, P.rep.zero, Filtration2.jointMeasure_zero (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [PartitionPath.sum_insert2, PartitionPath.sum_insert2, map_pi_weighted_sum_insert _ w hk, ← ih, ← P.jointMeasure_copy_scale hx hx' (c k) (hw k)]
    refine P.jointMeasure_add_disjoint ((hx.copyFiltration _).scale_transfer_props (hw k)) ((hx'.copyFiltration _).scale_transfer_props (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_image_copyIndex (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end LimitConstruction

theorem SystemTransform.weightedCopies_eq_sum (W : SystemTransform) (x : PartitionPath CoordSlot) :
    W.weightedCopies x = PartitionPath.sum2 Finset.univ fun c : W.s => (x.copyFiltration c).scale_transfer_props (W.w c) := by
  funext t
  simp only [SystemTransform.weightedCopies, PartitionPath.sum2, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => PartitionPath.scale_transfer_props (W.w c) (PartitionPath.copyFiltration c x) t).symm
  · exact (Finset.inf_attach W.s fun c => PartitionPath.scale_transfer_props (W.w c) (PartitionPath.copyFiltration c x) t).symm

end AuxiliaryTheory
