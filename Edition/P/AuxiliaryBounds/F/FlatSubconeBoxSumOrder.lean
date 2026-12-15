/- Reading edition
Shows box sums over finite sets in a flat subcone may be reordered across a double sum,
and that tagged slot relations are preserved by box sums of cone-valued families.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.ZeroEstimates.I.IntervalOverlapMarginalSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Order
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace PrimeCoordinates.DigitPartitions

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem boxSum_mem (h : FlatSubcone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem finset_box_sum_range_succ_head (h : FlatSubcone 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    coneSum (Finset.range (n + 1)) g = g 0 ⊞₂ coneSum (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [coneSum]
  | succ n ih =>
    have hB : coneSum (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      boxSum_mem h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, finset_box_sum_insert_of_flat h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      finset_box_sum_insert_of_flat h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.box_assoc2 hn h0 hB, box_comm (g (n + 1)) (g 0),
      h.box_assoc2 h0 hn hB]

theorem box_sum_comm (h : FlatSubcone 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (coneSum s fun i => coneSum t (f i)) = coneSum t fun j => coneSum s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [coneSum, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (DigitPartitions.finsetBoxSum_eq_zero fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [finset_box_sum_insert_of_flat h ha fun i hi => boxSum_mem h fun j hj => hf i hi j hj, ih hf',
      DigitPartitions.finsetBoxSum_box h ha' fun j hj => boxSum_mem h fun i hi => hf' i hi j hj]
    exact PrimeCoordinates.finsetBoxSum_congr fun j hj => (finset_box_sum_insert_of_flat h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}

theorem paired_generators_mem_common_cone2 {A B : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 A B)) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ x, Cone (S.generators2 n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.generators2 n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, hLattice6, hmem, -⟩ := S.exists_flat_subcone_orthogonal_cones (Uniform2.fin_two_of_pair h)
  exact ⟨ℒ, hLattice6, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem shiftedGlue_add_of_inf_le {κ : ZMod (p ^ n)} {x x' y y' : DigitFamily W n} (hx : ∀ E, Uniform2 E → Cone (S.generators2 n E) (x E))
    (hx' : ∀ E, Uniform2 E → Cone (S.generators2 n E) (x' E)) (hy : ∀ E, Uniform2 E → Cone (S.generators2 n E) (y E))
    (hy' : ∀ E, Uniform2 E → Cone (S.generators2 n E) (y' E)) (h : ExpansionData2.IsShiftCompatible κ x y) (h' : ExpansionData2.IsShiftCompatible κ x' y') :
    ExpansionData2.IsShiftCompatible κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := ExpansionData2.nondegenerate_pair_add_mul hE κ
  obtain ⟨ℒ, hLattice6, h₁, h₂⟩ := paired_generators_mem_common_cone2 S hK
  obtain ⟨ℒ', hLMem, h₁', h₂'⟩ := paired_generators_mem_common_cone2 S hE
  have hA := hK.of_pair_left
  have hB := hE.of_pair_left
  have hC := hE.snd
  simp only
  rw [DigitPartitions.FlatSubcone.box_box_comm hLattice6 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    DigitPartitions.FlatSubcone.box_box_comm hLMem (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem tagged_slot_box_sum {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → DigitFamily W n}
    (hx : ∀ i ∈ s, ∀ E, Uniform2 E → Cone (S.generators2 n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, Uniform2 E → Cone (S.generators2 n E) (y i E))
    (h : ∀ i ∈ s, ExpansionData2.IsShiftCompatible κ (x i) (y i)) :
    ExpansionData2.IsShiftCompatible κ (fun E => coneSum s fun i => x i E) fun E => coneSum s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [coneSum]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine ExpansionData2.IsShiftCompatible.congr (shiftedGlue_add_of_inf_le S (hx a (Finset.mem_insert_self a s)) (fun E hE => boxSum_mem
      (S.generator_cone_flat_polar_and_fixed hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => boxSum_mem
      (S.generator_cone_flat_polar_and_fixed hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact finset_box_sum_insert_of_flat (S.generator_cone_flat_polar_and_fixed hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact finset_box_sum_insert_of_flat (S.generator_cone_flat_polar_and_fixed hE).1 ha fun i hi => hy i hi E hE

end ZeroEstimates.Cone.Order
