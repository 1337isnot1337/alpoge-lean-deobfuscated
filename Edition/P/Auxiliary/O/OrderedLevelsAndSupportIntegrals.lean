/- Reading edition
Enumerates positive levels in increasing order, derives a summation by parts identity, and
bounds half support integrals of planar point sets cut off at each level.
-/

module

public import P.Auxiliary.C.CoverMultiplicityValueBounds
public import P.Auxiliary.P.PlanarHalfPerimeterFacts

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
open Flat (halfSupportIntegral)
variable {E : Finset ℝ}

structure OrderedLevels (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem exists_lp_isometry_of_opposite_pairs (hE : ∀ a ∈ E, 0 < a) : ∃ n e, OrderedLevels E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace OrderedLevels
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : OrderedLevels E n e)
include h

theorem exists_succ_eq_of_mem {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem nonneg2 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem scaled_adjoint_product_nonneg (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_succ_eq_of_mem ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem le_last_of_mem (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_succ_eq_of_mem ha
  exact h.mono.monotone (Fin.le_last _)

theorem eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem sum_gaps_eq_last : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end OrderedLevels

open Classical in
def verticesBelow (E : Finset ℝ) (y : ℝ) : Finset (SchemeVertex E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_vertices_below {y : ℝ} (b : Bool) : .inl b ∈ verticesBelow E y := by simp [verticesBelow]

theorem inr_mem_vertices_below_iff {y : ℝ} {a : E} : .inr a ∈ verticesBelow E y ↔ (a : ℝ) ≤ y := by
  simp only [verticesBelow, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem boolean_vertices (hE : ∀ a ∈ E, 0 < a) : booleanVertices E = verticesBelow E 0 := by
  ext (b | a)
  · cases b <;> simp [booleanVertices, inl_mem_vertices_below]
  · simp [booleanVertices, inr_mem_vertices_below_iff, hE a a.2]

theorem univ_eq_vertices_below {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = verticesBelow E y := by
  ext (b | a)
  · simp [inl_mem_vertices_below]
  · simp [inr_mem_vertices_below_iff, hy a a.2]

theorem variance_nonneg2 (j : ℕ) : 0 ≤ dyadicScale j := Real.sqrt_nonneg _

private theorem scaled_point_mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_plane_eq_sqrt2 (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem plane_zero_eq : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem half_support_vertices_below (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    halfSupportIntegral (fun v : verticesBelow E y => schemeLabels E j L v) = (L + y * dyadicScale j + √(L ^ 2 + (y * dyadicScale j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * dyadicScale j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (variance_nonneg2 j)
  have h1 : halfSupportIntegral (fun v : verticesBelow E y => schemeLabels E j L v) = halfSupportIntegral ![0, !₂[0, L], !₂[y * dyadicScale j, 0]] := by
    refine le_antisymm (halfSupport_mono_hull _ _ ?_) (halfSupport_mono_hull _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, hWitness⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (scaled_point_mem_segment (hE a a.2) (inr_mem_vertices_below_iff.1 hWitness) _)
    · fin_cases v
      · exact ⟨⟨_, inl_mem_vertices_below false⟩, rfl⟩
      · exact ⟨⟨_, inl_mem_vertices_below true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inl_mem_vertices_below false⟩, by simpa [schemeLabels] using plane_zero_eq⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_mem_vertices_below_iff.2 le_rfl⟩, rfl⟩
  rw [h1, halfSupport_triple, plane_zero_eq, dist_plane_eq_sqrt2, dist_plane_eq_sqrt2, dist_plane_eq_sqrt2]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem half_support_nontrue_le (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    halfSupportIntegral (fun v : base_proof E => schemeLabels E j L v) ≤ y * dyadicScale j := by
  refine (halfSupport_mono_hull _ ![0, !₂[y * dyadicScale j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hWitness⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [base_proof] at hWitness
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (scaled_point_mem_segment (hE a a.2) (hy a a.2) _)
  · rw [halfSupport_pair, plane_zero_eq, dist_plane_eq_sqrt2]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (variance_nonneg2 j))

omit hE

def HasPlanarSupportWeights (φ : WeightedValuationBounds (SchemeVertex E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (SchemeVertex E), .inl false ∈ S → φ.g S = halfSupportIntegral fun v : S => schemeLabels E j L v

namespace HasPlanarSupportWeights
variable {j} {φ : WeightedValuationBounds (SchemeVertex E)} (h : HasPlanarSupportWeights φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : OrderedLevels E n e) (hL : 0 < L)
include h he hL

theorem level_weight_bounds (k : Fin (n + 1)) : L + e k * dyadicScale j / 2 ≤ φ.g (verticesBelow E (e k)) ∧
    φ.g (verticesBelow E (e k)) ≤ L + e k * dyadicScale j / 2 + (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_vertices_below _), half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (he.eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * dyadicScale j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * dyadicScale j)])
  have h2 := (sqrt_sq_add_bounds (x := e k * dyadicScale j) hL).2
  have h3 : (e k * dyadicScale j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * dyadicScale j) ^ 2 / (2 * L) := by
    have := he.nonneg2 k
    have := variance_nonneg2 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * dyadicScale j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem boolean_vertices : φ.g (booleanVertices E) = L := by
  rw [PartitionTensorValues.boolean_vertices he.scaled_adjoint_product_nonneg, h _ (inl_mem_vertices_below _), half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univ_weight_le : φ.g univ ≤ L + e (Fin.last n) * dyadicScale j := by
  rw [univ_eq_vertices_below he.le_last_of_mem, h _ (inl_mem_vertices_below _), half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (he.eq_zero_or_mem _)]
  have h0 := mul_nonneg (he.nonneg2 (Fin.last n)) (variance_nonneg2 j)
  have : √(L ^ 2 + (e (Fin.last n) * dyadicScale j) ^ 2) ≤ L + e (Fin.last n) * dyadicScale j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem enlarged_size_le_seventh_power : φ.g (base_proof E) ≤ e (Fin.last n) * dyadicScale j :=
  (h _ false_mem_nontrue_vertices).trans_le (half_support_nontrue_le he.scaled_adjoint_product_nonneg j (he.nonneg2 _) he.le_last_of_mem)

end HasPlanarSupportWeights
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
