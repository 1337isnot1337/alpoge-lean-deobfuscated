/- Reading edition
For a metric cone with box addition, shows that vectors orthogonal to a cancelling pair
commute and regroup inside box sums, cancel against their opposite, and pair bilinearly
under the gram form.
-/

module

public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics

@[expose] public section


open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' m m' x y : X}

private theorem box_right_comm_of_orthogonal (hn : n ⊞₂ n' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [box_comm (x ⊞₂ n) y, ← Orthogonal2.box_assoc2 hn ny hxPolar, box_comm y x]

theorem Orthogonal2.box_box_comm2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y)
    (hMax2 : Orthogonal2 m m' x) (my : Orthogonal2 m m' y) (combinedGeneratorSystem : Orthogonal2 m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← Orthogonal2.box_assoc2 hm (Orthogonal2.box hm hMax2 combinedGeneratorSystem) my, box_right_comm_of_orthogonal hn hxPolar ny,
    Orthogonal2.box_assoc2 hm (Orthogonal2.box hm hMax2 my) combinedGeneratorSystem]

theorem Orthogonal2.box_box_cancel_opposite (hn : n ⊞₂ n' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [box_comm]
  have hOrthogonalNN : Orthogonal2 n' n n := (compatible_self_of_box_eq_zero hn).symm
  rw [← Orthogonal2.box_assoc2 hn' (Orthogonal2.box hn' hxPolar.symm hOrthogonalNN) ny.symm, box_right_comm_of_orthogonal hn hxPolar ny,
    Orthogonal2.field_point_ext_of_base_change hn (Orthogonal2.box hn hxPolar ny)]

theorem Orthogonal2.gram_add_add (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hxPolar : Orthogonal2 n n' x) (ny : Orthogonal2 n n' y)
    (nm : Orthogonal2 n n' m) (hMax2 : Orthogonal2 m m' x) (my : Orthogonal2 m m' y) (combinedGeneratorSystem : Orthogonal2 m m' n) :
    pairing2 (x ⊞₂ n) (y ⊞₂ m) = pairing2 x y + pairing2 n y + (pairing2 x m + pairing2 n m) := by
  rw [Orthogonal2.inner_box_left_of_compatible hm my (Orthogonal2.box hm hMax2 combinedGeneratorSystem), inner_comm (x ⊞₂ n) y, inner_comm (x ⊞₂ n) m,
    Orthogonal2.inner_box_left_of_compatible hn hxPolar ny, Orthogonal2.inner_box_left_of_compatible hn hxPolar nm, inner_comm y x, inner_comm y n, inner_comm m x, inner_comm m n]

end AuxiliaryTheory.MetricCone
