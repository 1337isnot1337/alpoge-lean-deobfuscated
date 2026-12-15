/- Reading edition
Constructs a flat subcone containing a family of mutually orthogonal opposite pairs in a
complete CAT(0) cone-metric space, and specializes this to compatible opposite pairs of
lattice filtrations with step cancellation.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone

theorem MetricCone.exists_flatSubcone_of_opposite_pairs {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {J : Type*} {x x' : J → X}
    (of_equiv2 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, Orthogonal2 (x i) (x' i) (x j) ∧ Orthogonal2 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Orthogonal2 (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, Orthogonal2 (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → Orthogonal2 y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, box_zero 0, fun j => compatible_zero _ _, fun j => compatible_zero _ _, fun z _ => by simp [Orthogonal2]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', smul_box_eq_zero h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).smul_left2 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', hCompat9⟩
    obtain ⟨h₁, h₂⟩ := box_opposite_pairs_compatible k h (hCompat9 y hy) (hCompat9 y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => Orthogonal2.box (of_equiv2 j) (hy j) (hw j), fun j => Orthogonal2.box (of_equiv2 j) (hy' j) (hw' j),
      fun z h => h₂ z (hCompat9 z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact Orthogonal2.inner_box_of_compatible h (hz y hy) (hz w hw)
  · exact ⟨x' j, of_equiv2 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (box_comm _ _).trans (of_equiv2 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem Filtration2.CompatibleOppositePairs.exists_flatSubcone_cancelsOnSteps {L : Type*} [CompleteValuedLattice L] {J : Type} {x x' : J → Filtration2 L} (h : Filtration2.CompatibleOppositePairs x x') :
    ∃ 𝒦 : Set (Filtration2 L), FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Filtration2.CancelsOnSteps (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := MetricCone.exists_flatSubcone_of_opposite_pairs (x := x) (x' := x') h.of_equiv2 fun i j =>
    ⟨((h.of_equiv2 i).compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels i j).1, ((h.of_equiv2 i).compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.of_equiv2 j).compatible_iff_inner_add_eq_zero y).2 (h₃ j y hy)⟩

end AuxiliaryTheory
