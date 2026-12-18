/- Reading edition
For x in orthogonalCore S, pairing with z distributes over x ⊞₂ y if y and z are
orthogonal to S. If each pair in S sums to zero and both endpoints are orthogonal to
the family, the core is a FlatSubcone and its orthogonal zero slices form box cones.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {S : Set (X × X)} {n n' x x' y z : X}

theorem orthogonal_of_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ pairing2 z n) (h₂ : 0 ≤ pairing2 z n') : PairingSumZero n n' z :=
  le_antisymm (inner_add_nonpos_of_box_eq_zero h z) (add_nonneg h₁ h₂)
theorem gram_box_nonneg (h₁ : 0 ≤ pairing2 z x) (h₂ : 0 ≤ pairing2 z y) : 0 ≤ pairing2 z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (inner_add_le_inner_box z x y)

def OrthogonalToFamily (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, PairingSumZero q.1 q.2 z
def orthogonalCore (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ OrthogonalToFamily S x ∧ OrthogonalToFamily S x' ∧ ∀ z, OrthogonalToFamily S z → PairingSumZero x x' z}
structure CompatibleOppositeFamily (S : Set (X × X)) : Prop where
  box_eq_zero : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  endpoints_orthogonalToFamily : ∀ q ∈ S, OrthogonalToFamily S q.1 ∧ OrthogonalToFamily S q.2

theorem orthogonalCore.orthogonalToFamily (hx : x ∈ orthogonalCore S) : OrthogonalToFamily S x := hx.choose_spec.2.1
theorem orthogonalCore.inner_box_right_of_compatible (hx : x ∈ orthogonalCore S) (hy : OrthogonalToFamily S y) (hz : OrthogonalToFamily S z) : pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm, PairingSumZero.inner_box_right_of_pairingSumZero o (k y hy) (k z hz), add_comm]
theorem orthogonalCore.box_assoc2 (hx : x ∈ orthogonalCore S) (hy : OrthogonalToFamily S y) (hz : OrthogonalToFamily S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm x (y ⊞₂ z), box_comm y z, PairingSumZero.box_assoc2 o (k z hz) (k y hy), box_comm z, box_comm x y]

namespace CompatibleOppositeFamily
variable (h : CompatibleOppositeFamily S)
include h
theorem fst_mem_orthogonalCore (hn : (n, n') ∈ S) : n ∈ orthogonalCore S :=
  ⟨n', h.box_eq_zero _ hn, (h.endpoints_orthogonalToFamily _ hn).1, (h.endpoints_orthogonalToFamily _ hn).2, fun _ hz => hz _ hn⟩
theorem orthogonal_to_family_box (hx : OrthogonalToFamily S x) (hy : OrthogonalToFamily S y) : OrthogonalToFamily S (x ⊞₂ y) :=
  fun q hq => PairingSumZero.box (h.box_eq_zero q hq) (hx q hq) (hy q hq)
theorem orthogonal_core_flat : FlatSubcone (orthogonalCore S) where
  zero := ⟨0, box_zero 0, fun q _ => compatible_zero _ _, fun q _ => compatible_zero _ _, fun z _ => by simp [PairingSumZero]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', smul_box_eq_zero o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).smul_left2 a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', hyBoxZero, hyOrth, ky', hYCompat⟩ =>
    have sum := box_opposite_pairs_compatible hyBoxZero o (hYCompat x k) (hYCompat x' k')
    ⟨x' ⊞₂ y', sum.1, h.orthogonal_to_family_box k hyOrth, h.orthogonal_to_family_box k' ky', fun z hz => sum.2 z (hYCompat z hz) (c z hz)⟩
  add _ hx _ hy _ hz := orthogonalCore.inner_box_right_of_compatible hx (orthogonalCore.orthogonalToFamily hy) (orthogonalCore.orthogonalToFamily hz)
theorem gram_zero_slice_subcone (hz : OrthogonalToFamily S z) : PrimeCoordinates.IsBoxCone {x | x ∈ orthogonalCore S ∧ pairing2 z x = 0} where
  zero := ⟨h.orthogonal_core_flat.zero, inner_zero_right2 z⟩
  smul a x hx := ⟨h.orthogonal_core_flat.smul a x hx.1, by rw [inner_smul_right2, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.orthogonal_core_flat.box x hx.1 y hy.1, by
    rw [orthogonalCore.inner_box_right_of_compatible hx.1 (orthogonalCore.orthogonalToFamily hy.1) hz, hx.2, hy.2, add_zero]⟩
end CompatibleOppositeFamily

end AuxiliaryTheory.MetricCone
