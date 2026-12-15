/- Reading edition
Bounds coordinates of cell centres, edge midpoints and extended grid points by 2, then
uses grid corners and bounded off-diagonal distances to bound a distortion quantity by
8√2.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2
public import P.Auxiliary.V.ValuationDistanceComparisonInequalitiesPart2
import P.Auxiliary.G.GridPointModelDistanceEstimates

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.GridCover
variable {g m : ℕ}

theorem dist_le_sum_abs_sub (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem abs_cellCenter_coord_le (s : ImportedHeightTransferSite g) (i : Fin 2) : |cellCenter s i| ≤ 2 := CellGrid.abs_cellCenter_coord_le s i

theorem abs_edgePoint_coord_le (e : GridEdge g) (i : Fin 2) : |edgeMidpoint e i| ≤ 2 :=
  CellGrid.abs_edgePoint_coord_le e i

theorem cellCenter_edgePoint_l1_dist (s : ImportedHeightTransferSite g) (l : CellSide) :
    |cellCenter s 0 - edgeMidpoint (cellEdge s l) 0| + |cellCenter s 1 - edgeMidpoint (cellEdge s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [CellGrid.cellCenter_eq_pointToModel s i, CellGrid.edgeMidpoint_cellEdge_eq, CellGrid.l1_dist_pointToModel_first]
  cases b <;> simp [CellGrid.mid_sub_gridNode, CellGrid.mid_sub_gridNode_succ]

theorem abs_gridPoint_coord_le (p : ExtendedGridPoint m) (i : Fin 2) : |extendedGridEmbedding p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem gridPoint_corner (hm : 0 < m) (a b : Bool) :
    extendedGridEmbedding (gridCorner m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [extendedGridEmbedding, gridCorner, hm'] <;> norm_num

def centerPoint (m : ℕ) : ExtendedGridPoint m := fun _ => ⟨2 * m, by omega⟩

theorem center_dist_le_four (hm : 0 < m) {d : ExtendedGridPoint m → ExtendedGridPoint m → ℝ} (hd : BoundedOffDiagonals d) (p : ExtendedGridPoint m) :
    d (centerPoint m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_sum_abs_sub _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [centerPoint, gridCorner, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, extendedGridEmbedding (centerPoint m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_gridPoint_coord_le p 0, abs_gridPoint_coord_le p 1]

private theorem gridCorner_injective (hm : 0 < m) {a b a' b' : Bool} (h : gridCorner m a b = gridCorner m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [gridCorner, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem adjacent_corner_dist_le_four (hm : 0 < m) {d : ExtendedGridPoint m → ExtendedGridPoint m → ℝ} (hd : BoundedOffDiagonals d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (gridCorner m a b) (gridCorner m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((dist_le_sum_abs_sub _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := gridCorner_injective hm h1
    obtain ⟨rfl, rfl⟩ := gridCorner_injective hm h2
    cases a <;> cases b <;> simp at h
  · rw [gridPoint_corner hm, gridPoint_corner hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem diagonal_sum_le_eight_mul_sqrt_two (hm : 0 < m) (F : TensorValuation (ExtendedGridPoint m)) (hd : BoundedOffDiagonals F.d) :
    diagonalCost F.d ≤ 8 * √2 := by
  have q := F.distance_bounds (gridCorner m true true) (gridCorner m true false) (gridCorner m false false)
    (gridCorner m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (gridCorner m a b) (gridCorner m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.d_nonneg _ _) (adjacent_corner_dist_le_four hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold diagonalCost
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (gridCorner m true true) (gridCorner m false false)
      - F.d (gridCorner m true false) (gridCorner m false true))]

end TensorWordExpansion.GridCover

end AuxiliaryTheory
