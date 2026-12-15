/- Reading edition
Defines strictly increasing enumerations of a positive finite set and vertex sets below a
threshold. Computes half-support integrals of explicit planar configurations and bounds
valuations satisfying the planar support weight condition.
-/

module

public import P.Auxiliary.B.BooleanVertexValueComparisonPart2
public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2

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

theorem exists_lp_isometry_of_opposite_pairs (hE : ∀ a ∈ E, 0 < a) : ∃ n e, OrderedLevels E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace OrderedLevels
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : OrderedLevels E n e)
include h

theorem exists_succ_eq_of_mem {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem nonneg2 (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem scaled_adjoint_product_nonneg (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_succ_eq_of_mem ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem le_last_of_mem (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_succ_eq_of_mem ha
  exact h.mono.monotone (Fin.le_last _)

theorem eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem sum_gaps_eq_last : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end OrderedLevels

open Classical in
def verticesBelow (E : Finset ℝ) (y : ℝ) : Finset (SchemeVertex E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_vertices_below {y : ℝ} (b : Bool) : .inl b ∈ verticesBelow E y := by
  simp [verticesBelow]

theorem inr_mem_vertices_below_iff {y : ℝ} {a : E} : .inr a ∈ verticesBelow E y ↔ (a : ℝ) ≤ y := by
  simp only [verticesBelow, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem boolean_vertices (hE : ∀ a ∈ E, 0 < a) : booleanVertices E = verticesBelow E 0 := by
  ext ((_ | _) | a) <;> simp [booleanVertices, inl_mem_vertices_below, inr_mem_vertices_below_iff, hE]

theorem univ_eq_vertices_below {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = verticesBelow E y := by
  ext ((_ | _) | a) <;> simp [inl_mem_vertices_below, inr_mem_vertices_below_iff, hy]

theorem variance_nonneg2 (j : ℕ) : 0 ≤ dyadicScale j := Real.sqrt_nonneg _

private theorem scaled_point_mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem dist_plane_eq_sqrt2 (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem plane_zero_eq : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem half_support_vertices_below (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    halfSupportIntegral (fun v : verticesBelow E y => schemeLabels E j L v) =
      (L + y * dyadicScale j + √(L ^ 2 + (y * dyadicScale j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * dyadicScale j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (variance_nonneg2 j)
  trans halfSupportIntegral ![(0 : EuclideanPlane), !₂[0, L], !₂[y * dyadicScale j, 0]]
  · apply le_antisymm <;> apply halfSupport_mono_hull
    · rintro ⟨(_ | _) | a, hWitness⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (scaled_point_mem_segment (hE _ a.2) (inr_mem_vertices_below_iff.1 hWitness) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, inl_mem_vertices_below _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, inl_mem_vertices_below _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, inl_mem_vertices_below _⟩, ?_⟩
          simp [schemeLabels, plane_zero_eq]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, inr_mem_vertices_below_iff.2 le_rfl⟩, rfl⟩
  rw [halfSupport_triple, plane_zero_eq]
  simp [dist_plane_eq_sqrt2, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem half_support_nontrue_le (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    halfSupportIntegral (fun v : base_proof E => schemeLabels E j L v) ≤ y * dyadicScale j := by
  refine (halfSupport_mono_hull _ ![(0 : EuclideanPlane), !₂[y * dyadicScale j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hWitness⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [base_proof] at hWitness
    · refine segment_subset_convexHull ?_ ?_ (scaled_point_mem_segment (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [halfSupport_pair, plane_zero_eq]
  simp [dist_plane_eq_sqrt2, Real.sqrt_sq (mul_nonneg hy0 (variance_nonneg2 j))]

omit hE

def HasPlanarSupportWeights (φ : WeightedValuationBounds (SchemeVertex E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (SchemeVertex E), .inl false ∈ S → φ.g S = halfSupportIntegral fun v : S => schemeLabels E j L v

namespace HasPlanarSupportWeights
variable {j} {φ : WeightedValuationBounds (SchemeVertex E)} (h : HasPlanarSupportWeights φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : OrderedLevels E n e) (hL : 0 < L)
include h he hL

theorem level_weight_bounds (k : Fin (n + 1)) : L + e k * dyadicScale j / 2 ≤ φ.g (verticesBelow E (e k)) ∧
    φ.g (verticesBelow E (e k)) ≤ L + e k * dyadicScale j / 2 + (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_vertices_below _), half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (he.eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * dyadicScale j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (sqrt_sq_add_bounds (x := e k * dyadicScale j) hL).2
  have h3 : (e k * dyadicScale j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.nonneg2 k) (variance_nonneg2 j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (variance_nonneg2 j)) 2) (by linarith)
  constructor <;> linarith

theorem boolean_vertices : φ.g (booleanVertices E) = L := by
  rw [PartitionTensorValues.boolean_vertices he.scaled_adjoint_product_nonneg, h _ (inl_mem_vertices_below _), half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem univ_weight_le : φ.g univ ≤ L + e (Fin.last n) * dyadicScale j := by
  have hX := mul_nonneg (he.nonneg2 (Fin.last n)) (variance_nonneg2 j)
  rw [PartitionTensorValues.univ_eq_vertices_below he.le_last_of_mem, h _ (inl_mem_vertices_below _),
    half_support_vertices_below he.scaled_adjoint_product_nonneg j hL.le (he.eq_zero_or_mem _)]
  have : √(L ^ 2 + (e (Fin.last n) * dyadicScale j) ^ 2) ≤ L + e (Fin.last n) * dyadicScale j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem enlarged_size_le_seventh_power : φ.g (base_proof E) ≤ e (Fin.last n) * dyadicScale j := by
  rw [h _ false_mem_nontrue_vertices]
  exact half_support_nontrue_le he.scaled_adjoint_product_nonneg j (he.nonneg2 _) he.le_last_of_mem

end HasPlanarSupportWeights
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
