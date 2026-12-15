/- Reading edition
For maps that are short off the diagonal and approximately preserve distances to boundary
targets, bounds per-edge defects and their total sum over a refined grid by terms in 1/m
and κ.
-/

module

public import P.Auxiliary.G.GridPointModelDistanceEstimates
public import P.Auxiliary.B.BasicPropertiesOfTensorValuations

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorWordExpansion.CellGrid

theorem sum_telescope_divNat {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : ExtendedGridPoint m → P) (Φ : EuclideanPlane → P)

def IsLipschitzOnSquare : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def ControlledApprox (κ : ℝ) : Prop :=
  ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (extendedGridEmbedding p)| ≤ κ

noncomputable def componentEntropy (s : ImportedHeightTransferSite (2 * m * h)) (l : CellSide) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l)) -
      F.d (Φ (edgeMidpoint (cellEdge s l))) (ι (target (leadingCoefficientSpace s) l)))

variable {F Φ}

theorem IsLipschitzOnSquare.dist_cellCenter_edgeMidpoint_le (hΦ : IsLipschitzOnSquare F Φ) (s : ImportedHeightTransferSite g) (l : CellSide) :
    F.d (Φ (cellCenter s)) (Φ (edgeMidpoint (cellEdge s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_cellCenter_coord_le s) (abs_edgePoint_coord_le _)).trans_eq ?_
  rw [cellCenter_eq_pointToModel s i, edgeMidpoint_cellEdge_eq, l1_dist_pointToModel_first]
  cases b <;> simp [mid_sub_gridNode, mid_sub_gridNode_succ]

theorem IsLipschitzOnSquare.componentEntropy_le_signed_diff (hΦ : IsLipschitzOnSquare F Φ) (s : ImportedHeightTransferSite (2 * m * h)) (i : Fin 2) (b : Bool) :
    componentEntropy F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (point2 i (gridNode2 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (leadingCoefficientSpace s) (i, b))) -
        F.d (Φ (point2 i (gridNode2 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (leadingCoefficientSpace s) (i, b)))) := by
  have k (b' : Bool) := (F.d_triangle _ (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) (i, b)))).trans
    (add_le_add ((F.d_comm _ _).trans_le (hΦ.dist_cellCenter_edgeMidpoint_le s (i, b'))) le_rfl)
  have hFalse := k false
  have hTrue := k true
  unfold componentEntropy
  cases b <;> simp only [edgeMidpoint_cellEdge_eq, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at hFalse hTrue ⊢ <;>
    linarith

variable {ι}

theorem IsLipschitzOnSquare.row_sum_componentEntropy_le (hΦ : IsLipschitzOnSquare F Φ) (hι : ControlledApprox F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, componentEntropy F ι Φ (axisPoint i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (point2 i (gridNode2 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (axisPoint i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : componentEntropy F ι Φ (axisPoint i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [selectedShiftedBase_self, selectedShiftedBase_rev, coarsen_selectedShiftedBase] using hΦ.componentEntropy_le_signed_diff ι (axisPoint i x r) i b
  have hSignedDiffLower (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := signed_dist_drop_ge hm i b a r
    have hAbsBound {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (abs_pointToModel_le_two i (abs_gridNode_le_two hn) (abs_mid_le_two r)) (target (axisPoint i a r.divNat) (i, b))
    have n0 := hAbsBound (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := hAbsBound (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_telescope_divNat, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => hSignedDiffLower a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have hLinearIdent : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem IsLipschitzOnSquare.sum_componentEntropy_le (hΦ : IsLipschitzOnSquare F Φ) (hι : ControlledApprox F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, componentEntropy F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_eq_sum_selectedShiftedBase i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.row_sum_componentEntropy_le hι hm i b r).trans_eq (by simp)

theorem ControlledApprox.abs_dist_cellCenter_target_sub_one_le (hι : ControlledApprox F ι Φ κ) (s : ImportedHeightTransferSite (2 * m * h)) (l : CellSide) :
    |F.d (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (abs_cellCenter_coord_le s) _) (abs_dist_cellCenter_target_sub_one_le2 s l))

theorem ControlledApprox.dist_boundary_target_le (hι : ControlledApprox F ι Φ κ) (e : Compatibility (2 * m * h)) :
    F.d (Φ (edgeMidpoint (boundaryEdge e))) (ι (boundaryTarget (coarsenBoundary e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (abs_edgePoint_coord_le (boundaryEdge e)) (boundaryTarget (coarsenBoundary e)))).1
  linarith [dist_boundaryEdge_coarsen_le e]

end AuxiliaryTheory.TensorWordExpansion.CellGrid
