/- Reading edition
Constructs a flat subcone from compatible opposite pairs and proves Gram additivity,
associativity and closure properties for points satisfying the associated orthogonality
conditions.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {S : Set (X × X)} {n n' x x' y z : X}

theorem orthogonal_of_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ pairing2 z n) (h₂ : 0 ≤ pairing2 z n') : Orthogonal2 n n' z :=
  le_antisymm (inner_add_nonpos_of_box_eq_zero h z) (add_nonneg h₁ h₂)
theorem gram_box_nonneg (h₁ : 0 ≤ pairing2 z x) (h₂ : 0 ≤ pairing2 z y) : 0 ≤ pairing2 z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (inner_box_left_of_compatible z x y)

def HasDefectBound (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, Orthogonal2 q.1 q.2 z
def orthogonalCore (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ HasDefectBound S x ∧ HasDefectBound S x' ∧ ∀ z, HasDefectBound S z → Orthogonal2 x x' z}
structure ProjectionCompatibleFamily (S : Set (X × X)) : Prop where
  of_equiv2 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  eval_pairing_cancels : ∀ q ∈ S, HasDefectBound S q.1 ∧ HasDefectBound S q.2

theorem orthogonalCore.admissibleMultiplicityFamilies (hx : x ∈ orthogonalCore S) : HasDefectBound S x := hx.choose_spec.2.1
theorem orthogonalCore.inner_box_left_of_compatible (hx : x ∈ orthogonalCore S) (hy : HasDefectBound S y) (hz : HasDefectBound S z) : pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm, Orthogonal2.inner_box_left_of_compatible o (k y hy) (k z hz), add_comm]
theorem orthogonalCore.box_assoc2 (hx : x ∈ orthogonalCore S) (hy : HasDefectBound S y) (hz : HasDefectBound S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm x (y ⊞₂ z), box_comm y z, Orthogonal2.box_assoc2 o (k z hz) (k y hy), box_comm z, box_comm x y]

namespace ProjectionCompatibleFamily
variable (h : ProjectionCompatibleFamily S)
include h
theorem mem_hom_iff_intertwines (hn : (n, n') ∈ S) : n ∈ orthogonalCore S :=
  ⟨n', h.of_equiv2 _ hn, (h.eval_pairing_cancels _ hn).1, (h.eval_pairing_cancels _ hn).2, fun _ hz => hz _ hn⟩
theorem orthogonal_to_family_box (hx : HasDefectBound S x) (hy : HasDefectBound S y) : HasDefectBound S (x ⊞₂ y) :=
  fun q hq => Orthogonal2.box (h.of_equiv2 q hq) (hx q hq) (hy q hq)
theorem orthogonal_core_flat : FlatSubcone (orthogonalCore S) where
  zero := ⟨0, box_zero 0, fun q _ => compatible_zero _ _, fun q _ => compatible_zero _ _, fun z _ => by simp [Orthogonal2]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', smul_box_eq_zero o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).smul_left2 a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', hySpec, equivC, ky', constantFamily2⟩ =>
    have sum := box_opposite_pairs_compatible hySpec o (constantFamily2 x k) (constantFamily2 x' k')
    ⟨x' ⊞₂ y', sum.1, h.orthogonal_to_family_box k equivC, h.orthogonal_to_family_box k' ky', fun z hz => sum.2 z (constantFamily2 z hz) (c z hz)⟩
  add _ hx _ hy _ hz := orthogonalCore.inner_box_left_of_compatible hx (orthogonalCore.admissibleMultiplicityFamilies hy) (orthogonalCore.admissibleMultiplicityFamilies hz)
theorem gram_zero_slice_subcone (hz : HasDefectBound S z) : PrimeCoordinates.TangentRealization {x | x ∈ orthogonalCore S ∧ pairing2 z x = 0} where
  zero := ⟨h.orthogonal_core_flat.zero, inner_zero_right2 z⟩
  smul a x hx := ⟨h.orthogonal_core_flat.smul a x hx.1, by rw [inner_smul_right2, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.orthogonal_core_flat.box x hx.1 y hy.1, by
    rw [orthogonalCore.inner_box_left_of_compatible hx.1 (orthogonalCore.admissibleMultiplicityFamilies hy.1) hz, hx.2, hy.2, add_zero]⟩
end ProjectionCompatibleFamily

end AuxiliaryTheory.MetricCone
