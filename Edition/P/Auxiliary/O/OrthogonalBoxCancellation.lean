/- Reading edition
Proves interchange and cancellation identities for box sums involving opposite pairs and
expands their Gram pairing under mutual orthogonality assumptions.
-/

module

public import P.Auxiliary.O.OppositePairsAndCompatibleTranslations

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' m m' x y : X}

theorem Orthogonal2.box_box_comm2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y)
    (hMax2 : Orthogonal2 m m' x) (my : Orthogonal2 m m' y) (combinedGeneratorSystem : Orthogonal2 m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← Orthogonal2.box_assoc2 hm (Orthogonal2.box hm hMax2 combinedGeneratorSystem) my, box_comm (x ⊞₂ n), ← Orthogonal2.box_assoc2 hn ny hxPolar, box_comm y,
    Orthogonal2.box_assoc2 hm (Orthogonal2.box hm hMax2 my) combinedGeneratorSystem]

theorem Orthogonal2.box_box_cancel_opposite (hn : n ⊞₂ n' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (box_comm _ _).trans hn
  rw [Orthogonal2.box_box_comm2 hn hn' hxPolar ny hxPolar.symm ny.symm (compatible_self_of_box_eq_zero hn).symm, hn, box_zero]

theorem Orthogonal2.gram_sum_le_gram_box_box (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y)
    (nm : Orthogonal2 n n' m) (hMax2 : Orthogonal2 m m' x) (my : Orthogonal2 m m' y) (combinedGeneratorSystem : Orthogonal2 m m' n) :
    pairing2 (x ⊞₂ n) (y ⊞₂ m) = pairing2 x y + pairing2 n y + (pairing2 x m + pairing2 n m) := by
  rw [Orthogonal2.inner_box_left_of_compatible hm my (Orthogonal2.box hm hMax2 combinedGeneratorSystem), inner_comm _ y, inner_comm _ m, Orthogonal2.inner_box_left_of_compatible hn hxPolar ny, Orthogonal2.inner_box_left_of_compatible hn hxPolar nm,
    inner_comm y, inner_comm y, inner_comm m, inner_comm m]

end AuxiliaryTheory.MetricCone
