/- Reading edition
Shows a folded box-sum of stabilizer-fixed points stays fixed, and that for nondegenerate
families the squared norm of a box-sum of cones equals the sum of their individual cone
pairings.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.F.FieldConeGramAndScales
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas
public import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.SlotExtension.SlotApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem fixedByStabilizer_foldr_boxSum {K : Type} [Field K] {W : EquivariantModel K} {ι Γ : Type} (Z : SampleDomain → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, Invariant2 Z (u i)) : Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem norm_sq_finsetBoxSum_cone_eq_sum (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, IsDecreasingProfile n (a i))
    {E : ι → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 (fun o i => E i o)) :
    norm2 (coneSum s fun i => w.toBase5.cone2 P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.blockMinGram P n (a i) (a i) := by
  have hcone : (fun i => w.toBase5.cone2 P n (a i) (E i)) =
      fun i => (w.toBase5.core P).shiftIncrement (layeredDigitSum (w.toBase5.sys P h7) n (a i) (E i)) := by
    funext i
    unfold ZeroEstimates.Setup2.cone2
    rw [dif_pos h7]
  rw [hcone, ← Core.shift_increment_finset_box_sum (w.toBase5.core P) s fun i => layeredDigitSum (w.toBase5.sys P h7) n (a i) (E i), ((w.toBase5.core P).pushforward_gram_and_norm_from_zero _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.blockMinGram P n (a i) (a i)]
  unfold coneSum
  have hl : ∀ i ∈ s.toList, IsDecreasingProfile n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, normOf_box_sq]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.toBase5.sys P h7).generator_cone_flat_polar_and_fixed (Uniform2.one2 hE i)).2 _
      (Cone.layered_digit_sum_mem_cone (w.toBase5.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      Uniform2.indep_of_index_ne hE fun t h => hi (h ▸ t.2)
    have hfix := fixedByStabilizer_foldr_boxSum (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => layeredDigitSum (w.toBase5.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.toBase5.sys P h7).generator_cone_flat_polar_and_fixed (Uniform2.one2 hE j)).2 _
          (Cone.layered_digit_sum_mem_cone (w.toBase5.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [gram_eq_zero_of_indep hind hN.1 hN.2 hfix, ← inner_self,
      Cone.gram_layered_digit_sum (w.toBase5.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (Uniform2.one2 hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end ZeroEstimates.Field.Quantitative2.SlotExtension.SlotApprox
