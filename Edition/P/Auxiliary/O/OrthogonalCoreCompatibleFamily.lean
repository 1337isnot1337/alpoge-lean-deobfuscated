/- Reading edition
Defines defect bounds and the orthogonal core of a family of opposite pairs in a metric
cone, showing compatible families give a flat cone with additive inner products and
associativity.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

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

theorem orthogonalCore.admissibleMultiplicityFamilies (hx : x ∈ orthogonalCore S) : HasDefectBound S x :=
  hx.choose_spec.2.1
theorem orthogonalCore.inner_box_left_of_compatible (hx : x ∈ orthogonalCore S) (hy : HasDefectBound S y) (hz : HasDefectBound S z) :
    pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [box_comm, Orthogonal2.inner_box_left_of_compatible h (hp y hy) (hp z hz), add_comm]
theorem orthogonalCore.box_assoc2 (hx : x ∈ orthogonalCore S) (hy : HasDefectBound S y) (hz : HasDefectBound S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [box_comm] using (Orthogonal2.box_assoc2 h (hp z hz) (hp y hy)).symm
namespace ProjectionCompatibleFamily
variable (h : ProjectionCompatibleFamily S)
include h
theorem mem_hom_iff_intertwines (hn : (n, n') ∈ S) : n ∈ orthogonalCore S :=
  ⟨n', h.of_equiv2 _ hn, (h.eval_pairing_cancels _ hn).1, (h.eval_pairing_cancels _ hn).2, fun _ hz => hz _ hn⟩
theorem orthogonal_to_family_box (hx : HasDefectBound S x) (hy : HasDefectBound S y) : HasDefectBound S (x ⊞₂ y) :=
  fun q hq => Orthogonal2.box (h.of_equiv2 q hq) (hx q hq) (hy q hq)
theorem flat_subcone_generated : FlatSubcone (orthogonalCore S) :=
  ⟨⟨0, box_zero 0, fun _ _ => compatible_zero _ _, fun _ _ => compatible_zero _ _, fun _ _ => by simp [Orthogonal2]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ => ⟨a • x', smul_box_eq_zero e a, fun q hq => (hk q hq).smul a,
      fun q hq => (hk' q hq).smul a, fun z hz => (hp z hz).smul_left2 a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ =>
      let ⟨o, p⟩ := box_opposite_pairs_compatible f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.orthogonal_to_family_box hk hl, h.orthogonal_to_family_box hk' hl', fun z hz => p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz => orthogonalCore.inner_box_left_of_compatible hx (orthogonalCore.admissibleMultiplicityFamilies hy) (orthogonalCore.admissibleMultiplicityFamilies hz)⟩
theorem orthogonal_slice_condition (hz : HasDefectBound S z) : PrimeCoordinates.IsBoxCone {x | x ∈ orthogonalCore S ∧ pairing2 z x = 0} :=
  ⟨⟨h.flat_subcone_generated.zero, inner_zero_right2 z⟩,
    fun a x ⟨hx, e⟩ => ⟨h.flat_subcone_generated.smul a x hx, by simp [inner_smul_right2, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ => ⟨h.flat_subcone_generated.box x hx y hy, by
      simp [orthogonalCore.inner_box_left_of_compatible hx (orthogonalCore.admissibleMultiplicityFamilies hy) hz, e, f]⟩⟩
end ProjectionCompatibleFamily

end AuxiliaryTheory.MetricCone
