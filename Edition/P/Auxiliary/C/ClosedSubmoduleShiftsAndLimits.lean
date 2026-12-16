/- Reading edition
Proves Closed2.scale2 is an additive action antitone in t preserving lattice and
matrix operations and T.rel, shifting volume by -t * card ι on T.L. Shows stepIndex
additivity under finite pairwise T.rel, plus closedInf and bounded closedSup limits.
-/

module

public import P.Auxiliary.C.ClosedSublatticesAndValuationScaling
import P.Auxiliary.M.MonotoneLimitsOfClosedSubmodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.lattice_le_closed ι (T.base_pow_mem ι)
theorem le_of_le_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.joinShiftedUnit φ S') : S ≤ S' :=
  ClosedSubmoduleTheory.le_of_le_joinShiftedUnit hS hS' h
theorem shift_zero (hS : S ∈ T.C ι) : T.scale2 0 S = S :=
  ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.scale_mem 0 S hS) hS fun φ => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_shift 0 φ hS, ClosedSubmoduleTheory.shift_zero3 (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS), sub_zero]
theorem shift_add5 (s t : ℝ) (hS : S ∈ T.C ι) : T.scale2 (s + t) S = T.scale2 s (T.scale2 t S) :=
  ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.scale_mem _ S hS) (T.scale_mem s _ (T.scale_mem t S hS)) fun φ => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_shift _ φ hS, ClosedSubmoduleTheory.joinShiftedUnit_shift s φ (T.scale_mem t S hS), ClosedSubmoduleTheory.joinShiftedUnit_shift t _ hS,
      ClosedSubmoduleTheory.shift_add4 s t (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS), sub_sub]
private theorem shift_neg_shift (t : ℝ) (hS : S ∈ T.C ι) : T.scale2 (-t) (T.scale2 t S) = S := by
  rw [← shift_add5 _ _ hS, neg_add_cancel, shift_zero hS]
private theorem shift_shift_neg (t : ℝ) (hS : S ∈ T.C ι) : T.scale2 t (T.scale2 (-t) S) = S := by
  rw [← shift_add5 _ _ hS, add_neg_cancel, shift_zero hS]
private theorem shift_mono (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.scale2 t S ≤ T.scale2 t S' :=
  le_of_le_joinShiftedUnit (T.scale_mem t S hS) (T.scale_mem t S' hS') fun n => (ClosedSubmoduleTheory.le_joinShiftedUnit n _).trans <| by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_shift t _ hS, ClosedSubmoduleTheory.joinShiftedUnit_shift t _ hS']
    exact ClosedSubmoduleTheory.shift_mono3 t (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS) (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS') (ClosedSubmoduleTheory.joinShiftedUnit_mono _ h)
theorem scale_le_scale_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t S ≤ T.scale2 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, shift_mono t hS hS'⟩
  simpa only [shift_neg_shift t hS, shift_neg_shift t hS'] using shift_mono (-t) (T.scale_mem t S hS) (T.scale_mem t S' hS') h
private theorem shift_le_iff_le_neg_shift (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t S ≤ S' ↔ S ≤ T.scale2 (-t) S' := by
  rw [← scale_le_scale_iff t hS (T.scale_mem _ S' hS'), shift_shift_neg t hS']
private theorem le_shift_iff_neg_shift_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.scale2 t S' ↔ T.scale2 (-t) S ≤ S' := by
  rw [← scale_le_scale_iff t (T.scale_mem _ S hS) hS', shift_shift_neg t hS]
theorem shift_antitone {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.scale2 t S ≤ T.scale2 s S := by
  rw [← sub_add_cancel t s, shift_add5 _ _ hS]
  exact T.scale_le_self _ (sub_nonneg.2 h) _ (T.scale_mem s S hS)
theorem shift_bot (t : ℝ) : T.scale2 t (⊥ : T.Sub ι) = ⊥ :=
  ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.scale_mem t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_shift t φ (T.bot_mem' ι), joinShiftedUnit, joinShiftedUnit, bot_sup_eq, bot_sup_eq, ClosedSubmoduleTheory.shift_shift_unit]
theorem shift_sup (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t (S ⊔ S') = T.scale2 t S ⊔ T.scale2 t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.scale_mem t S hS) (T.scale_mem t S' hS')
  exact le_antisymm
    ((shift_le_iff_le_neg_shift t hs ht).2 (sup_le ((shift_le_iff_le_neg_shift t hS ht).1 le_sup_left) ((shift_le_iff_le_neg_shift t hS' ht).1 le_sup_right)))
    (sup_le (shift_mono t hS hs le_sup_left) (shift_mono t hS' hs le_sup_right))
theorem shift_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t (S ⊓ S') = T.scale2 t S ⊓ T.scale2 t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.scale_mem t S hS) (T.scale_mem t S' hS')
  exact le_antisymm (le_inf (shift_mono t hs hS inf_le_left) (shift_mono t hs hS' inf_le_right))
    ((le_shift_iff_neg_shift_le t ht hs).2 (le_inf ((le_shift_iff_neg_shift_le t ht hS).1 inf_le_left) ((le_shift_iff_neg_shift_le t ht hS').1 inf_le_right)))
theorem shift_map (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.scale2 t (S.map g) = (T.scale2 t S).map g := by
  have hg := T.mapMem g S hS
  refine ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.scale_mem t _ hg) (T.mapMem g _ (T.scale_mem t S hS)) fun φ => ?_
  rw [ClosedSubmoduleTheory.joinShiftedUnit_shift t φ hg, ClosedSubmoduleTheory.joinShiftedUnit_map, ClosedSubmoduleTheory.shift_map_sup t g (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS) (ClosedSubmoduleTheory.shifted_unit_mem _), ClosedSubmoduleTheory.shift_shift_unit,
    ClosedSubmoduleTheory.joinShiftedUnit_map, ClosedSubmoduleTheory.joinShiftedUnit_shift t φ hS]
theorem shift_inf_comap (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale2 t (S ⊓ B.comap2 g) = T.scale2 t S ⊓ (T.scale2 t B).comap2 g := by
  have hs := T.inf_comap g S hS B hB
  have ht := T.inf_comap g _ (T.scale_mem t S hS) _ (T.scale_mem t B hB)
  refine le_antisymm (le_inf (shift_mono t hs hS inf_le_left) (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_))
    ((le_shift_iff_neg_shift_le t ht hs).2 (le_inf ((le_shift_iff_neg_shift_le t ht hS).1 inf_le_left) (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_)))
  · rw [← shift_map t g hs]
    exact shift_mono t (T.mapMem g _ hs) hB (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right)
  · rw [← shift_map _ g ht]
    exact (le_shift_iff_neg_shift_le t (T.mapMem g _ ht) hB).1 (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right)
theorem shift_blockSum (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale2 t (S.blockSum B) = (T.scale2 t S).blockSum (T.scale2 t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.blockSum Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← SubmoduleModel.Sub.map_blockSum_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, SubmoduleModel.Sub.map_one2]
  rw [e, e, shift_sup t (T.mapMem _ S hS) (T.mapMem _ B hB), shift_map t _ hS, shift_map t _ hB]
private theorem finset_sup_mem_closed {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem shift_finset_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.scale2 t (s.sup A) = s.sup fun j => T.scale2 t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact shift_bot t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, shift_sup t (h j) (finset_sup_mem_closed s h), ih]
private theorem pow_eq_sup_coordinate_maps (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (coordinateMatrix ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => SubmoduleModel.Sub.mem_comap_coordinateMatrix.2 (SubmoduleModel.Sub.mem_pow.1 hx j))
    (SubmoduleModel.Sub.inf_comap_le_of_sum_eq_one _ _ (sum_coordinate_projection_eq_one ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (coordinateMatrix ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [SubmoduleModel.Sub.pow_unit] using SubmoduleModel.Sub.map_pow_le (coordinateMatrix ℤ fun _ : Unit => j).transpose n
theorem pow_mem_closed {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [pow_eq_sup_coordinate_maps]
  exact finset_sup_mem_closed _ fun _ => T.mapMem _ n h
theorem pow_mem_lattice {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := MeasuredLattice.pow_mem h
theorem shift_pow (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.scale2 t (n.pow ι) = (T.scale2 t n).pow ι := by
  rw [pow_eq_sup_coordinate_maps, pow_eq_sup_coordinate_maps, shift_finset_sup t _ fun _ => T.mapMem _ n h]
  simp only [shift_map t _ h]
theorem pow_unit (n : T.Sub Unit) : n.pow Unit = n := SubmoduleModel.Sub.pow_unit n
theorem matrixSpan_mem_closed (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubmoduleModel.Sub.matrixCombination v V ∈ T.C ι := finset_sup_mem_closed _ fun i => T.mapMem _ _ (h i)
theorem shift_matrixSpan (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.scale2 t (SubmoduleModel.Sub.matrixCombination v V) = SubmoduleModel.Sub.matrixCombination v fun i => T.scale2 t (V i) :=
  (shift_finset_sup t _ fun i => T.mapMem _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => shift_map t _ (h i))
theorem shift_mem_lattice (t : ℝ) (hS : S ∈ T.L ι) : T.scale2 t S ∈ T.L ι := ClosedSubmoduleTheory.shift_mem_lattice t hS
private theorem tendsto_rel_joinShiftedUnit_aux (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := ClosedSubmoduleTheory.rel_joinShiftedUnit_mono S S'
  rw [ClosedSubmoduleTheory.rel_eq_iSup_join_shifted_unit hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_scale_scale (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.scale2 t S) (T.scale2 t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_rel_joinShiftedUnit_aux (T.scale_mem t S hS) (T.scale_mem t S' hS'))
    (((tendsto_rel_joinShiftedUnit_aux hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [ClosedSubmoduleTheory.joinShiftedUnit_shift t φ hS, ClosedSubmoduleTheory.joinShiftedUnit_shift t φ hS', ClosedSubmoduleTheory.rel_shift_shift3 t (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS) (ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice _ hS'), sub_eq_add_neg]
  rfl
theorem volume_shift (t : ℝ) (hS : S ∈ T.L ι) :
    T.toMeasuredLattice.relativeVolume (T.scale2 t S) = T.toMeasuredLattice.relativeVolume S - t * Fintype.card ι := by
  rw [ClosedSubmoduleTheory.shift_eq_neg_lattice_shift t hS, MeasuredLattice.volume_shift2, neg_mul, sub_eq_add_neg]
theorem mem_lattice_iff_rel_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, ClosedSubmoduleTheory.mem_lattice_of_rel_unit_ne_top hS⟩
theorem rel_base_pow_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := ClosedSubmoduleTheory.rel_base_pow_ne_top hS
theorem tendsto_volume_joinShiftedUnit (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toMeasuredLattice.relativeVolume (T.joinShiftedUnit φ S)) atTop (𝓝 (T.toMeasuredLattice.relativeVolume S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.scale2 φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toMeasuredLattice.relativeVolume S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := MeasuredLattice.volume_sub_volume (N := T.toMeasuredLattice) ⟨_, ClosedSubmoduleTheory.joinShiftedUnit_mem_lattice φ (T.lattice_le_closed ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_eq_zero_of_le (ClosedSubmoduleTheory.le_joinShiftedUnit φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toMeasuredSystem.rel_sup_left_comm _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_rel_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S')) atTop (𝓝 (T.rel S S')) := tendsto_rel_joinShiftedUnit_aux hS hS'
theorem stepIndex_eq_volume_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.stepIndex S S' = T.toMeasuredLattice.relativeVolume S - T.toMeasuredLattice.relativeVolume S' :=
  (MeasuredLattice.volume_sub_volume (N := T.toMeasuredLattice) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem stepIndex_eq_rel_sub_of_le {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (hRelFinite : T.rel S' D ≠ ∞) :
    T.stepIndex S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf_right] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at hRelFinite
  rw [stepIndex, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add hRelFinite.1 hRelFinite.2, inf_comm S' S]
  ring
theorem stepIndex_add (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.stepIndex S U = T.stepIndex S S' + T.stepIndex S' U := by
  have hRelFinite : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_triangle _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf_right]
    · rw [T.rel_inf_right]
      exact T.toMeasuredSystem.rel_mono_left inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, hRelFinite⟩) (T.rel_triangle _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [stepIndex_eq_rel_sub_of_le l₁ inf_le_right (fin S h₁) (fin U h₄), stepIndex_eq_rel_sub_of_le l₁ l₂ (fin S h₁) hRelFinite,
    stepIndex_eq_rel_sub_of_le l₂ inf_le_right hRelFinite (fin U h₄)]
  ring
theorem closedInf_antitone_tendsto {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.isClosedGLB (Set.range A) (T.closedInf (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.joinShiftedUnit φ (T.closedInf (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := ClosedSubmoduleTheory.exists_closedGLB_of_antitone hA anti
  rw [ClosedSubmoduleTheory.closedInf_eq_of_isClosedGLB hS]
  exact ⟨hS, lim⟩
theorem closedSup_monotone_tendsto {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.isClosedLUB (Set.range A) (T.closedSup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.closedSup (Set.range A)) (T.joinShiftedUnit φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := ClosedSubmoduleTheory.exists_closedLUB_of_monotone hA mono hU le
  rw [ClosedSubmoduleTheory.closedSup_eq_of_isClosedLUB hS]
  exact ⟨hS, lim⟩
end Closed2

end AuxiliaryTheory
