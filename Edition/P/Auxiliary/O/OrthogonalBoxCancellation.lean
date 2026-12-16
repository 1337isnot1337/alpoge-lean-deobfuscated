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

theorem PairingSumZero.box_box_comm2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (nx : PairingSumZero n n' x) (ny : PairingSumZero n n' y)
    (mx : PairingSumZero m m' x) (my : PairingSumZero m m' y) (mn : PairingSumZero m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← PairingSumZero.box_assoc2 hm (PairingSumZero.box hm mx mn) my, box_comm (x ⊞₂ n), ← PairingSumZero.box_assoc2 hn ny nx, box_comm y,
    PairingSumZero.box_assoc2 hm (PairingSumZero.box hm mx my) mn]

theorem PairingSumZero.box_box_cancel_opposite (hn : n ⊞₂ n' = 0) (nx : PairingSumZero n n' x) (ny : PairingSumZero n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (box_comm _ _).trans hn
  rw [PairingSumZero.box_box_comm2 hn hn' nx ny nx.symm ny.symm (compatible_self_of_box_eq_zero hn).symm, hn, box_zero]

theorem PairingSumZero.gram_add_add (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (nx : PairingSumZero n n' x) (ny : PairingSumZero n n' y)
    (nm : PairingSumZero n n' m) (mx : PairingSumZero m m' x) (my : PairingSumZero m m' y) (mn : PairingSumZero m m' n) :
    pairing2 (x ⊞₂ n) (y ⊞₂ m) = pairing2 x y + pairing2 n y + (pairing2 x m + pairing2 n m) := by
  rw [PairingSumZero.inner_box_right_of_pairingSumZero hm my (PairingSumZero.box hm mx mn), inner_comm _ y, inner_comm _ m, PairingSumZero.inner_box_right_of_pairingSumZero hn nx ny, PairingSumZero.inner_box_right_of_pairingSumZero hn nx nm,
    inner_comm y, inner_comm y, inner_comm m, inner_comm m]

end AuxiliaryTheory.MetricCone
