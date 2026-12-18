/- Reading edition
In a complete CAT(0) MetricCone, builds a FlatSubcone for mutually compatible
opposite pairs (x j ⊞₂ x' j = 0) via pairs compatible with the family-compatible
locus, and specializes to CompatibleOppositePairs of Filtration2 with CancelsOnSteps.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone

theorem MetricCone.exists_flatSubcone_of_opposite_pairs {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {J : Type*} {x x' : J → X}
    (hPairSumZero : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, PairingSumZero (x i) (x' i) (x j) ∧ PairingSumZero (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, PairingSumZero (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, PairingSumZero (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → PairingSumZero y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, box_zero 0, fun j => compatible_zero _ _, fun j => compatible_zero _ _, fun z _ => by simp [PairingSumZero]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', smul_box_eq_zero h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).smul_left2 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', hwRel⟩
    obtain ⟨h₁, h₂⟩ := box_opposite_pairs_compatible k h (hwRel y hy) (hwRel y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => PairingSumZero.box (hPairSumZero j) (hy j) (hw j), fun j => PairingSumZero.box (hPairSumZero j) (hy' j) (hw' j),
      fun z h => h₂ z (hwRel z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact PairingSumZero.inner_box_of_compatible h (hz y hy) (hz w hw)
  · exact ⟨x' j, hPairSumZero j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (box_comm _ _).trans (hPairSumZero j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem Filtration2.CompatibleOppositePairs.exists_flatSubcone_cancelsOnSteps {L : Type*} [CompleteValuedLattice L] {J : Type} {x x' : J → Filtration2 L} (h : Filtration2.CompatibleOppositePairs x x') :
    ∃ 𝒦 : Set (Filtration2 L), FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Filtration2.CancelsOnSteps (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := MetricCone.exists_flatSubcone_of_opposite_pairs (x := x) (x' := x') h.isOpposite fun i j =>
    ⟨((h.isOpposite i).compatible_iff_inner_add_eq_zero _).1 (h.cancelsOnSteps i j).1, ((h.isOpposite i).compatible_iff_inner_add_eq_zero _).1 (h.cancelsOnSteps i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.isOpposite j).compatible_iff_inner_add_eq_zero y).2 (h₃ j y hy)⟩

end AuxiliaryTheory
