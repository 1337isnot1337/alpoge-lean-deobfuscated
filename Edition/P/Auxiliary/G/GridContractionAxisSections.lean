/- Reading edition
Analyzes grid contraction using axis sections and cell edges, proving surjectivity of
edges, sum and vanishing rules, an absolute value bound and the tensor power formula for
line estimates.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2
public import P.Auxiliary.B.BasicPropertiesOfTensorValuations

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.MonicPolynomialData
variable {g k : ℕ} {Q : Type}

def axisSection (i : Fin 2) (a n : Fin g) : ImportedHeightTransferSite g := fun t => if t = i then a else n

theorem cellEdge_axisSection (i : Fin 2) (a n : Fin g) (b : Bool) :
    cellEdge (axisSection i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [cellEdge, axisSection, this]

theorem exists_cellEdge_eq (v : GridEdge g) : ∃ s l, cellEdge s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨axisSection i (Fin.last g) n, (i, true), by simp [cellEdge_axisSection]⟩
  | cast a => exact ⟨axisSection i a n, (i, false), by simp [cellEdge_axisSection]⟩

theorem edge_constant_iff (e : GridEdge g → Q) :
    (∀ s i, e (cellEdge s (i, true)) = e (cellEdge s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [cellEdge_axisSection] using h (axisSection i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem gridContraction_oppositeSideDelta : gridContraction2 (fun _ : ImportedHeightTransferSite g => oppositeSideDelta Q) = line_estimates g Q := by
  funext x
  have key : ∀ e : GridEdge g → Q, ((∀ p, e (boundaryEdge p) = x p) ∧
      ∀ s i, e (cellEdge s (i, true)) = e (cellEdge s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [edge_constant_iff]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [gridContraction2, oppositeSideDelta, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, line_estimates]

theorem gridContraction_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : ImportedHeightTransferSite g → ι → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => ∑ i, B s i) = ∑ i : ImportedHeightTransferSite g → ι, gridContraction2 fun s => B s (i s) := by
  funext x
  simp only [gridContraction2, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem gridContraction_eq_zero_of_factor {B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ} {s : ImportedHeightTransferSite g} (h : B s = 0) : gridContraction2 B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem gridContraction_ite (c : ImportedHeightTransferSite g → Prop) [DecidablePred c] (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => if c s then B s else 0) = if ∀ s, c s then gridContraction2 B else 0 := by
  split_ifs with h
  · exact congrArg gridContraction2 (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact gridContraction_eq_zero_of_factor (s := s) (if_neg hs)

theorem abs_gridContraction_le (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (x) :
    |(gridContraction2 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (GridEdge g → Q) → ImportedHeightTransferSite g → CellSide → Q := fun e s l => e (cellEdge s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := exists_cellEdge_eq v
    exact congrFun (congrFun h s) l
  have h1 : |(gridContraction2 B x : ℝ)| ≤ ∑ e : GridEdge g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [gridContraction2, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : ImportedHeightTransferSite g → CellSide → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : ImportedHeightTransferSite g → CellSide → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem intRestricts_push_boundary (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    IntRestricts (push boundaryEdge (gridContraction2 B)) (bigTensor fun s => push (cellEdge s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, boundaryEdge p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [localApply_sum_kernel]
  simp only [Finset.sum_apply, localApply_functional, push, bigTensor, gridContraction2]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem val_gridContraction_le {P : Type} (F : TensorValuation P) (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (mkLabeled (gridContraction2 B) (Φ ∘ boundaryEdge)) ≤ ∑ s, F.val (mkLabeled (B s) (Φ ∘ cellEdge s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' boundaryEdge (gridContraction2 B) Φ]
    refine (F.upper_companion (intRestricts_push_boundary B).upper_companion Φ).trans_eq ?_
    rw [F.bigTensor _ (fun s => push_ne_zero (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [gridContraction_eq_zero_of_factor hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.nonneg2 _

omit [Fintype Q] in
theorem tensorPow_lineEstimates (n : ℕ) (x : Compatibility g → Fin n → Q) :
    scale2 n (line_estimates g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [scale2, line_estimates, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem exists_tensorPow_grid_refinement [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : Compatibility (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Compatibility a → Fin n → Q,
      scale2 n (line_estimates a Q) x = scale2 j (line_estimates (a * h) (Fin k → Q)) fun e => r e (x (coarsenBoundary e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [tensorPow_lineEstimates, tensorPow_lineEstimates]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [coarsenBoundary]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [coarsenBoundary, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end TensorWordExpansion.MonicPolynomialData

end AuxiliaryTheory
