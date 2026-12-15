/- Reading edition
Shows that a lift preserving joins of filtration steps preserves shifted overlaps and
distances between filtrations with finite step ranges.
-/

module

public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
public import P.Auxiliary.F.FiltrationMetricCompletenessPart2
public import P.Auxiliary.I.ImportedChainMetricSpace
public import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.CenteredFiltrations
open AuxiliaryTheory MeasureTheory

theorem isLUB_range_sup {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem finite_range_step_sup {a b : Filtration2 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem finite_range_shift {b : Filtration2 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.translate2 r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem lub_map_sup_of_lift_sup {a b : Filtration2 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.placeImage (a.step c ⊔ b.step c') = v.placeImage (a.step c) ⊔ v.placeImage (b.step c')) :
    (v.lubMap (a ⊔ b)).pt.1 = (v.lubMap a).pt.1 ⊔ (v.lubMap b).pt.1 := by
  have key : (fun β : ℝ => v.T.scale2 (-β) (v.placeImage ((a ⊔ b).step β))) =
      fun β => v.T.scale2 (-β) (v.placeImage (a.step β)) ⊔ v.T.scale2 (-β) (v.placeImage (b.step β)) := by
    funext β
    show v.T.scale2 (-β) (v.placeImage (a.step β ⊔ b.step β)) = _
    rw [hex, Closed2.shift_sup (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.lubMapSpec (a ⊔ b) (finite_range_step_sup ha hb)
  rw [key] at h1
  exact h1.unique (isLUB_range_sup (v.lubMapSpec a ha) (v.lubMapSpec b hb))

theorem shift_overlap_eq_moment_sub (a b : Filtration2 𝔏) (r : ℝ) : Filtration2.shiftOverlap a b r = (a ⊔ b.translate2 r).mean2 - (b.translate2 r).mean2 := by
  rw [Filtration2.firstMoment_eq_integral, Filtration2.firstMoment_eq_integral,
    ← integral_sub (Filtration2.integrable_val_step_sub _) (Filtration2.integrable_val_step_sub _)]
  unfold Filtration2.shiftOverlap
  congr 1
  funext c
  have e1 : (a ⊔ b.translate2 r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.translate2 r).step c = b.step (c - r) := rfl
  rw [ValuedLattice.rel_eq_val_sup_sub, e1, e2]
  ring

theorem lub_map_shift_overlap_eq_moment_sub {a b : Filtration2 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.placeImage (a.step c ⊔ b.step c') = v.placeImage (a.step c) ⊔ v.placeImage (b.step c')) (r : ℝ) :
    ImportedChain.shiftOverlap (v.lubMap a) (v.lubMap b) r = (a ⊔ b.translate2 r).mean2 - (b.translate2 r).mean2 := by
  have hShiftLubPtEq : ShiftValuedLattice.shift r (v.lubMap b).pt = (v.lubMap (b.translate2 r)).pt := by
    apply Subtype.ext
    rw [v.map_shift]
    show ((v.T.toMeasuredLattice.shift r Unit) (v.lubMap b).pt).1 = _
    rw [v.T.tensorPowEqShift (-r) (v.lubMap b).pt, neg_neg]
  have hex' : ∀ c c', v.placeImage (a.step c ⊔ (b.translate2 r).step c') =
      v.placeImage (a.step c) ⊔ v.placeImage ((b.translate2 r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.lubMap a).pt ⊔ (v.lubMap (b.translate2 r)).pt = (v.lubMap (a ⊔ b.translate2 r)).pt := by
    apply Subtype.ext
    rw [lub_map_sup_of_lift_sup v ha (finite_range_shift hb r) hex']
    rfl
  unfold ImportedChain.shiftOverlap
  rw [hShiftLubPtEq, ValuedLattice.rel_eq_val_sup_sub, hj]
  show v.volume3 (v.lubMap (a ⊔ b.translate2 r)) - v.volume3 (v.lubMap (b.translate2 r)) = _
  rw [v.height_map2, v.height_map2]

theorem dist_lub_map_eq_of_lift_sup {a b : Filtration2 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.placeImage (a.step c ⊔ b.step c') = v.placeImage (a.step c) ⊔ v.placeImage (b.step c')) :
    dist (v.lubMap a) (v.lubMap b) = dist a b := by
  have hex' : ∀ c c', v.placeImage (b.step c ⊔ a.step c') = v.placeImage (b.step c) ⊔ v.placeImage (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap]
  simp_rw [lub_map_shift_overlap_eq_moment_sub v ha hb hex, lub_map_shift_overlap_eq_moment_sub v hb ha hex', shift_overlap_eq_moment_sub]

end ZeroEstimates.CenteredFiltrations
