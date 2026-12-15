/- Reading edition
Relates the relative measure of nested lattice elements to volume differences and shows
volume is monotone. Constructs suprema or infima of monotone sequences with limiting
volume, plus least upper bounds of bounded families.
-/

module
public import P.Auxiliary.L.LatticeGrowthRateViaShifts
import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RelShift
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_eq_ofReal_volume_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toMeasuredLattice.volume3 S - T.toMeasuredLattice.volume3 S') := by
  rw [← stepIndex_eq_volume_sub hS hS', Closed2.stepIndex, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (MeasuredLattice.rel_ne_top ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem volume_mono (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toMeasuredLattice.volume3 S' ≤ T.toMeasuredLattice.volume3 S := by
  have h := stepIndex_eq_volume_sub hS hS'
  rw [Closed2.stepIndex, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem exists_lub_of_volume_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toMeasuredLattice.volume3 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toMeasuredLattice.volume3 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toMeasuredLattice.exists_upper_bound_tendsto_volume ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toMeasuredLattice.volume3 b.1))) fun n => ?_
  exact (T.rel_triangle _ (a n) U).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), add_zero, rel_eq_ofReal_volume_sub b.2 (ha n) (hb n)])

theorem exists_glb_of_volume_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toMeasuredLattice.volume3 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toMeasuredLattice.volume3 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toMeasuredLattice.exists_lower_bound_tendsto_volume ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toMeasuredLattice.volume3 b.1))) fun n => ?_
  exact (T.rel_triangle U (a n) _).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), zero_add, rel_eq_ofReal_volume_sub (ha n) b.2 (hb n)])

theorem exists_lub_directed {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.scale2 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toMeasuredLattice.volume3 '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact volume_mono hS hX.1 (hX.2 le)⟩
  have w : T.scale2 φ (T.o.pow ι) ∈ K := ⟨shift_mem_lattice φ (T.base_mem_closed ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, huTendstoSup⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toMeasuredLattice.volume3 w⟩ bdd
  choose X hX hXNondeg7 using huTendstoSup
  have arithmetic_action_mem_domain : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, hbIsLUB, hbVolume⟩ := exists_lub_of_volume_tendsto (fun n => (arithmetic_action_mem_domain n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (hXNondeg7 n).symm) tendsto_const_nhds
      (fun n => volume_mono (arithmetic_action_mem_domain n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, arithmetic_action_mem_domain n, rfl⟩)
  have hbMemK : b ∈ K := ⟨hbL, fun U hU => hbIsLUB.2 (by rintro _ ⟨n, rfl⟩; exact (arithmetic_action_mem_domain n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => hbMemK.2 hU⟩
  have hc : b ⊔ T.joinShiftedUnit φ g ∈ K := sup_mem b hbMemK _ ⟨T.supShiftedOriginMem φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.joinShiftedUnit φ g ≤ b := T.strict (by
    rw [rel_eq_ofReal_volume_sub hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, hbVolume]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.joinShiftedUnit φ g from le_sup_left).trans (le_sup_right.trans hcb)

end AuxiliaryTheory.RelShift
