/- Reading edition
Links T.rel to volume differences on T.L ι. Builds LUBs and GLBs of volume-convergent
monotone sequences, and LUBs for G ⊆ T.C ι bounded in T.L ι with a shifted base.
-/

module

public import P.Auxiliary.S.ShiftOverlapAsymptoticsAndRank
import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.LatticeGrowth
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_eq_ofReal_volume_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toMeasuredLattice.relativeVolume S - T.toMeasuredLattice.relativeVolume S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle _ _ _)
  rw [← stepIndex_eq_volume_sub hS hS', stepIndex, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem volume_mono (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toMeasuredLattice.relativeVolume S' ≤ T.toMeasuredLattice.relativeVolume S :=
  (T.toMeasuredLattice.strictMono_volume ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem exists_lub_of_volume_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toMeasuredLattice.relativeVolume (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toMeasuredLattice.relativeVolume b = v := by
  obtain ⟨b, le, lim'⟩ := T.toMeasuredLattice.exists_upper_bound_tendsto_volume ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_asymptotic_const (l := atTop) (.of_eventually_le_tendsto_zero
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toMeasuredLattice.relativeVolume b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_anti_right _ (hU ⟨n, rfl⟩)).trans_eq (rel_eq_ofReal_volume_sub b.2 (ha n) (le n))

theorem exists_glb_of_volume_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toMeasuredLattice.relativeVolume (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toMeasuredLattice.relativeVolume b = v := by
  obtain ⟨b, le, lim'⟩ := T.toMeasuredLattice.exists_lower_bound_tendsto_volume ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_asymptotic_const (l := atTop) (.of_eventually_le_tendsto_zero
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toMeasuredLattice.relativeVolume b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_mono_left (hU ⟨n, rfl⟩) _).trans_eq (rel_eq_ofReal_volume_sub (ha n) b.2 (le n))

theorem exists_lub_of_bddAbove {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.scale2 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have hGenMem : ∀ g (hg : g ∈ G), (⟨_, T.supShiftedOriginMem φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, hNSpec⟩ := ValuedLattice.exists_lub_directed (s := s)
    (fun J hMemBounds J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (hMemBounds hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, hGenMem _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J hMemBounds => volume_mono hS J.2 (hMemBounds le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (hGenMem g hg)),
    fun U hU => T.le_of_rel_small fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hDeltaLt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 hDeltaLt.1
  obtain ⟨_, ⟨J, hMemBounds, rfl⟩, lt, -⟩ := hNSpec.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_anti_right _ (hMemBounds hU)).trans ((rel_eq_ofReal_volume_sub N.2 J.2 (hN.1 hMemBounds)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans hDeltaLt.2.le

end AuxiliaryTheory.LatticeGrowth
