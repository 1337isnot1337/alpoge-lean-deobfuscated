/- Reading edition
Bounds labeled tensor valuations under shifts and at fixed multiplicities. For each ε > 0
and large m, chooses q uniformly in h and k. With bounded off-diagonals and cell bound σ,
approximate square embeddings control glued valuations plus a weighted diagonal cost.
-/

module

public import P.Auxiliary.G.GridContractionTensorEstimates
public import P.Auxiliary.G.GridGeodesicApproximationBounds
public import P.Auxiliary.A.ApproximateFlatSquareEmbedding
public import P.Auxiliary.G.GeodesicExtensionOfFunctionals
import P.Auxiliary.P.PlanarGridDistanceBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem val_labeled_le_add_log_card_mul_dist {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (mkLabeled T y') ≤ F.val (mkLabeled T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.val_le_move_all T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem val_labeled_le_of_near_point {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (mkLabeled T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := val_labeled_le_add_log_card_mul_dist F T (fun _ => z) y
  rw [F.constLabel_zero T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_fun_eq_mul (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem val_restricted_product_le {P : Type} (F : TensorValuation P) (L : Fin 3 → (CellSide → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : CellSide → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : CellSide → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * restrictedMultiplicityTensor L k τ M x) ≠ 0) :
    F.val (mkLabeled (fun x : CellSide → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * restrictedMultiplicityTensor L k τ M x) y) ≤
      #M * F.val (mkLabeled (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (CellSide → {i // i ∉ M} → Q) → ℚ := fun u => restrictedMultiplicityTensor L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : RatRestricts (fun x : CellSide → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * restrictedMultiplicityTensor L k τ M x)
      (tensor2 (bigTensor (X := fun (_ : M) (_ : CellSide) => Q) fun _ => L 0) R) :=
    RatRestricts.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, remaining_factor_congr L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.val_le_of_ratRestricts hres y).trans ((F.val_prod_le_add _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.bigTensor _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (val_labeled_le_of_near_point F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_card_fun_eq_mul, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [CellSide, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem val_fixedMultiplicityTensor_le {P : Type} (F : TensorValuation P) (L : Fin 3 → (CellSide → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : CellSide → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (mkLabeled (fixedMultiplicityTensor L k τ) y) ≤ μ * (F.val (mkLabeled (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have hTNonneg : 0 ≤ t := (F.d_nonneg ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.g_le_sum_d y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : fixedMultiplicityTensor L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : CellSide → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * restrictedMultiplicityTensor L k τ M x := funext fun x => by
    rw [tensor_sum_eq_sum_initial_zero_sets L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : fixedMultiplicityTensor L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.d_nonneg ..
    have hNonneg := F.nonneg2 (mkLabeled (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.val_sum_le_log_card _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := val_restricted_product_le F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (val_labeled_le_add_log_card_mul_dist F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem val_le_entropy_bound {P : Type} (G : GeodesicValuation P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (CellSide → Q) → ℚ)
    (τ : CellMultiplicities g k) (μ : GridCell g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : GridCell g → P) (Φ : GridEdge g → P)
    (c : GridCell g → CellSide → P) (y : BoundaryIndex g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (mkLabeled (L 0) (c s)) ≤ σ)
    (hCellDistance : ∀ s l, G.d (z s) (Φ (cellEdge s l)) ≤ 1 / g)
    (hInterpErrorSum : ∑ s, ∑ l, G.d (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) ≤ ε * g)
    (hBoundaryDist : ∀ e, G.d (Φ (boundaryEdge e)) (y e) ≤ ε) :
    G.val (mkLabeled (multiplicityContraction L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (mkLabeled (L 0) fun l => G.interp (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.val_le_convex_of_segment (L 0) (fun _ => z s) (c s) _ hr fun l => G.interp_distances (z s) (c s l) _ hr
    rw [G.constLabel_zero (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have hValLe : ∀ s, G.val (mkLabeled (fixedMultiplicityTensor L k fun c => τ s c) (Φ ∘ cellEdge s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) := fun s => by
    have h := val_fixedMultiplicityTensor_le G.toTensorValuation L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ cellEdge s)
      (fun l => G.interp (z s) (c s l) (1 / g)) (hCellDistance s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.d_nonneg (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have hSumLe5 := (val_gridContraction_le G.toTensorValuation _ Φ).trans (sum_le_sum fun s _ => hValLe s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at hSumLe5
  have hSumDist : ∑ e, G.d (Φ (boundaryEdge e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => hBoundaryDist e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hGlue := val_labeled_le_add_log_card_mul_dist G.toTensorValuation (multiplicityContraction L τ) (Φ ∘ boundaryEdge) y
  rw [log_card_fun_eq_mul, Fintype.card_fin] at hGlue
  have hLogNonneg : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hInterpErrorSum hLogNonneg
  have h2 := mul_le_mul_of_nonneg_left hSumDist hLogNonneg
  unfold multiplicityContraction at hGlue ⊢
  simp only [Function.comp] at hGlue hSumLe5
  linarith

theorem eventually_val_glued_tensor_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CellMultiplicities (2 * m * h) k)
      (μ : GridCell (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ), BoundedOffDiagonals F.d →
      (∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) →
      F.val (mkLabeled (multiplicityContraction L τ) fun e => boundaryTarget (coarsenBoundary e)) + h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_grid_geodesic_error_le (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hInterpErrorSum⟩ hm
  obtain ⟨γ, hγ, hApproxEmbed⟩ :=
    exists_square_approx_embedding extendedGridEmbedding 2 κ two_pos hκ (gridCorner m) (GridGeometry.gridPoint_corner hm) GridGeometry.abs_gridPoint_coord_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : diagonalCost F.d < 8 * √2 - γ
  ·
    have hGlueF := val_labeled_le_of_near_point F (multiplicityContraction L τ) (GridGeometry.centerPoint m) (fun e => boundaryTarget (coarsenBoundary e))
      fun _ => GridGeometry.center_dist_le_four hm hd _
    rw [log_card_fun_eq_mul] at hGlueF
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hGlueF
    have hSigmaNonneg : 0 ≤ σ := (F.nonneg2 _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at hGlueF
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.exists_geodesic_valuation
    simp only [diagonalCost, TensorValuation.comap_d, not_lt] at hdiag
    obtain ⟨Φ, hlip, hPhiSpec⟩ := hApproxEmbed G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := hInterpErrorSum h hh G ι Φ hlip hPhiSpec
    have hAux := val_le_entropy_bound G hg L τ μ hμ (fun s => Φ (cellCenter s)) (fun e => Φ (edgeMidpoint e))
      (fun s l => ι (target (coarsenCell s) l)) (fun e => ι (boundaryTarget (coarsenBoundary e))) (fun s => hσ (coarsenCell s))
      (fun s l => (hlip _ _ (GridGeometry.abs_cellCenter_coord_le s) (GridGeometry.abs_edgePoint_coord_le _)).trans_eq (GridGeometry.cellCenter_edgePoint_l1_dist s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (GridGeometry.diagonal_sum_le_eight_mul_sqrt_two hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add hAux h1).trans_eq ?_
    ring

end TensorWordExpansion

end AuxiliaryTheory
