/- Reading edition
Constructs a flat subcone containing mutually compatible opposite pairs in a complete
CAT(0) metric cone and specializes the construction to filtrations.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {J : Type*} {x x' : J → X}

private def IsOrthogonalToAll (x x' : J → X) (z : X) : Prop := ∀ j, Orthogonal2 (x j) (x' j) z

private def orthogonalPairs (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ IsOrthogonalToAll x x' y ∧ IsOrthogonalToAll x x' y' ∧ ∀ z, IsOrthogonalToAll x x' z → Orthogonal2 y y' z}

private theorem flat_subcone_of_opposite_pairs (of_equiv2 : ∀ j, x j ⊞₂ x' j = 0) : FlatSubcone (orthogonalPairs x x') where
  zero := ⟨0, box_zero 0, fun _ => compatible_zero _ _, fun _ => compatible_zero _ _, fun z _ => by simp [Orthogonal2]⟩
  smul c _ := fun ⟨a', o, hCancelA, ka', hp⟩ => ⟨c • a', smul_box_eq_zero o c, fun j => (hCancelA j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).smul_left2 c⟩
  box a := by
    rintro ⟨a', o, hCancelA, ka', hp⟩ b ⟨b', o', hbAux, kb', hq⟩
    obtain ⟨e, hEquiv⟩ := box_opposite_pairs_compatible o' o (hq a hCancelA) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => Orthogonal2.box (of_equiv2 j) (hCancelA j) (hbAux j),
      fun j => Orthogonal2.box (of_equiv2 j) (ka' j) (kb' j), fun z hz => hEquiv z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact Orthogonal2.inner_box_left_of_compatible o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem MetricCone.exists_flatSubcone_of_opposite_pairs {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
    {J : Type*} {x x' : J → X} (of_equiv2 : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, Orthogonal2 (x i) (x' i) (x j) ∧ Orthogonal2 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Orthogonal2 (x j) (x' j) y :=
  ⟨orthogonalPairs x x', flat_subcone_of_opposite_pairs of_equiv2,
    fun j => ⟨⟨x' j, of_equiv2 j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (box_comm _ _).trans (of_equiv2 j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem Filtration2.CompatibleOppositePairs.exists_flatSubcone_cancelsOnSteps {L : Type*} [CompleteValuedLattice L] {J : Type} {x x' : J → Filtration2 L}
    (h : Filtration2.CompatibleOppositePairs x x') :
    ∃ 𝒦 : Set (Filtration2 L), FlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, Filtration2.CancelsOnSteps (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := MetricCone.exists_flatSubcone_of_opposite_pairs h.of_equiv2 fun i j =>
    ⟨(h.of_equiv2 i).compatible_iff_params_ok.1 (h.eval_pairing_cancels i j).1, (h.of_equiv2 i).compatible_iff_params_ok.1 (h.eval_pairing_cancels i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.of_equiv2 j).compatible_iff_params_ok.2 (p j y hy)⟩

end AuxiliaryTheory
