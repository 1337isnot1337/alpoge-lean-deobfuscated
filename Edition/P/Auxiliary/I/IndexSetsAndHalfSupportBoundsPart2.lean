/- Reading edition
Defines position maps and index sets over auxiliary nodes, proves membership and image
lemmas, and bounds half-support integrals of selected position sets by those of node or
cluster positions.
-/

module

public import P.Auxiliary.P.PlanarGrowthSelectiveBoxTensorsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B V : Type} {D : PlanarGrowthData B}

def indexPosition (D : PlanarGrowthData B) : Q D → EuclideanPlane :=
  Sum.elim D.pos (Sum.elim (fun j => D.pos (D.selectedPoint j)) D.position2)

open Classical in
def indexSet (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) :=
  {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_indexSet (v : V) : (Sum.inl v : V ⊕ Q D) ∉ indexSet V r := by
  simp [indexSet]
@[simp] theorem inr_mem_indexSet_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ indexSet V r ↔ r q := by
  simp [indexSet]

theorem indexSet_mono (h : ∀ q, r q → r' q) : indexSet V r ⊆ indexSet V r' := by
  rintro (v | q) hp
  · simp at hp
  · exact inr_mem_indexSet_iff.2 (h q (inr_mem_indexSet_iff.1 hp))

theorem extendedPositions_image_indexSet (y : V → EuclideanPlane) : D.extendedPositions y '' (indexSet V r : Finset _) = indexPosition D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · simp at hp
    · exact ⟨q, inr_mem_indexSet_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_indexSet_iff.2 hq, rfl⟩

theorem indexPosition_image_bounded (r : Q D → Prop) : Bornology.IsBounded (indexPosition D '' {q | r q}) :=
  ((Set.toFinite _).image _).isBounded

theorem nodePoints_bounded (b : B) : Bornology.IsBounded (D.nodePoints b) :=
  ((Set.toFinite {a | D.node a = b}).image D.pos).isBounded

theorem left_node_image_eq_nodePoints (b : B) : indexPosition D '' {q | q.isLeft ∧ auxNode D q = b} = D.nodePoints b := by
  ext x
  constructor
  · rintro ⟨a | j, ⟨hl, hn⟩, rfl⟩
    · exact ⟨a, hn, rfl⟩
    · simp at hl
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem halfPerimeter_segment_endpoints (j : D.J) :
    halfSupportIntegral2 (indexPosition D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.segmentLength j := by
  change halfSupportIntegral2 (indexPosition D '' {.inr (.inl j), .inr (.inr j)}) = _
  rw [Set.image_pair, ← Matrix.range_cons_cons_empty _ _ ![], ← halfSupport_eq_halfPerimeter, halfSupport_pair]
  rfl

theorem halfPerimeter_single_index (q₀ : Q D) : halfSupportIntegral2 (indexPosition D '' {q | q = q₀}) = 0 := by
  change halfSupportIntegral2 (indexPosition D '' {q₀}) = 0
  rw [Set.image_singleton, halfPerimeter_singleton]

theorem halfPerimeter_component_indices_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (i : D.C) :
    halfSupportIntegral2 (indexPosition D '' {q | auxClass D q = some i}) ≤ halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) := by
  refine halfPerimeter_mono ?_ ((Set.toFinite _).image _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.selectedPoint j, (hD.hIndexOfEdge j).trans hq, rfl⟩
  · cases hq

theorem halfPerimeter_node_subset_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) {b : B}
    (h : ∀ q, r q → auxNode D q = b) :
    halfSupportIntegral2 (indexPosition D '' {q | r q}) ≤ halfSupportIntegral2 (D.nodePoints b) := by
  rw [← halfPerimeter_convexHull (nodePoints_bounded b)]
  refine halfPerimeter_mono ?_ (isBounded_convexHull.2 (nodePoints_bounded b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ (D.nodePoints b) ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ (D.nodePoints b) ⟨D.selectedPoint j, h _ hq, rfl⟩
  · obtain rfl : D.segmentNode j = b := h _ hq
    exact hD.segment_endpoint_mem_region j

end AuxiliaryTheory.PlanarValuation.TensorGrowth
