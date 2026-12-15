/- Reading edition
Combines label perturbation estimates and tensor word expansions to bound valuations of
glued grid tensors with explicit binomial and approximation costs.
-/

module

public import P.Auxiliary.G.GridContractionTensorExpansion
public import P.Auxiliary.G.GeodesicInterpolationEdgeDistortionPart2
public import P.Auxiliary.F.FourPointPlanarEmbeddingConstructionPart2
public import P.Auxiliary.G.GeodesicEmbeddingOfTensorValuationsPart2
import P.Auxiliary.G.GridDistortionCornerBoundsPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem val_labeled_le_add_log_card_mul_dist {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (mkLabeled T y') ≤ F.val (mkLabeled T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.val_le_move_all T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem val_labeled_le_of_near_point {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (mkLabeled T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := val_labeled_le_add_log_card_mul_dist F T (fun _ => z) y
  rw [F.preservesRelation2 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_fun_eq_mul (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem val_restricted_product_le {P : Type} (F : TensorValuation P) (L : Fin 3 → (CellSide → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : CellSide → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : CellSide → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * combined_hypotheses L k τ M x) ≠ 0) :
    F.val (mkLabeled (fun x : CellSide → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * combined_hypotheses L k τ M x) y) ≤
      #M * F.val (mkLabeled (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (CellSide → ↥Mᶜ → Q) → ℚ := fun u =>
    combined_hypotheses L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := val_labeled_le_of_near_point F R z y ht
  simp only [log_card_fun_eq_mul, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (mkLabeled (tensor2 (bigTensor fun _ : ↥M => L 0) R) y) :=
        F.upper_companion (RatRestricts.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [tensor2, bigTensor, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact remaining_factor_congr L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.val_prod_le_add _ _ y
    _ ≤ _ := by
      rw [F.bigTensor _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem val_fixedMultiplicityTensor_le {P : Type} (F : TensorValuation P) (L : Fin 3 → (CellSide → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : CellSide → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (mkLabeled (fixedMultiplicityTensor L k τ) y) ≤
      μ * (F.val (mkLabeled (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have htNonneg : 0 ≤ t := (F.d_nonneg _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.g_le_sum_d y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : fixedMultiplicityTensor L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.nonneg2 (mkLabeled (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.d_nonneg (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg htNonneg hQ)
    nlinarith
  rw [(funext (tensor_sum_eq_sum_initial_zero_sets L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.val_sum_le_log_card _ y (s := μ * (F.val (mkLabeled (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := val_restricted_product_le F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (val_labeled_le_add_log_card_mul_dist F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem val_le_entropy_bound {P : Type} (G : GeodesicValuation P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CountingAndHeightBounds g k) (μ : ImportedHeightTransferSite g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : ImportedHeightTransferSite g → P) (Φ : GridEdge g → P)
    (c : ImportedHeightTransferSite g → CellSide → P) (y : Compatibility g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (mkLabeled (L 0) (c s)) ≤ σ)
    (hDistLe18 : ∀ s l, G.d (z s) (Φ (cellEdge s l)) ≤ 1 / g)
    (hSumDistLe : ∑ s, ∑ l, G.d (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) ≤ ε * g)
    (productConfig : ∀ e, G.d (Φ (boundaryEdge e)) (y e) ≤ ε) :
    G.val (mkLabeled (glue2 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have hValBound : ∀ s, G.val (mkLabeled (fixedMultiplicityTensor L k fun c => (τ s c : ℕ)) (Φ ∘ cellEdge s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := val_fixedMultiplicityTensor_le G.toTensorValuation L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ cellEdge s)
      (fun l => G.interp (z s) (c s l) (1 / g)) fun l => hDistLe18 s l
    have hWitness := G.toTensorValuation.isBetweenAt_of_affine (L 0) (fun _ => z s) (c s) (fun l => G.interp (z s) (c s l) (1 / g)) hr
      fun l => G.interp_spec _ _ _ hr
    rw [G.preservesRelation2 (L 0) (fun _ => z s) fun _ _ => rfl] at hWitness
    have e1 := mul_le_mul_of_nonneg_left hWitness (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have hMuMulLeKMul := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.d_nonneg _ _ :
        0 ≤ ∑ l, G.d (G.interp (z s) (c s l) (1 / g)) (Φ (cellEdge s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := val_labeled_le_add_log_card_mul_dist G.toTensorValuation (glue2 L τ) (Φ ∘ boundaryEdge) y
  rw [log_card_fun_eq_mul, Fintype.card_fin] at hΦ
  have hSumDistLeCardMul := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ boundaryEdge) e) (y e)) ε fun e _ => productConfig e
  have hGluedValLe : G.val (mkLabeled (glue2 L τ) (Φ ∘ boundaryEdge)) ≤
      ∑ s, G.val (mkLabeled (fixedMultiplicityTensor L k fun c => (τ s c : ℕ)) (Φ ∘ cellEdge s)) := val_gridContraction_le _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => hValBound s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum hSumDistLeCardMul
  push_cast at hsum hSumDistLeCardMul
  have hk := mul_le_mul_of_nonneg_left hSumDistLeCardMul (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left hSumDistLe (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem eventually_val_glued_tensor_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CountingAndHeightBounds (2 * m * h) k)
      (μ : ImportedHeightTransferSite (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ), BoundedOffDiagonals F.d →
      (∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) →
      F.val (mkLabeled (glue2 L τ) fun e => boundaryTarget (coarsenBoundary e)) +
          h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_grid_geodesic_error_le (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := exists_square_approx_embedding (extendedGridEmbedding (m := m)) 2 κ two_pos hκ (gridCorner m)
    (GridCover.gridPoint_corner hm) GridCover.abs_gridPoint_coord_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have hSigmaNonneg : 0 ≤ σ := (F.nonneg2 _).trans (hσ fun _ => ⟨0, by omega⟩)
  have hMuLeK : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have hLogProductNonneg : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : diagonalCost F.d < 8 * √2 - γ
  · have hWitness := val_labeled_le_of_near_point F (glue2 L τ) (GridCover.centerPoint m) (fun e => boundaryTarget (coarsenBoundary e)) (t := 4)
      fun e => GridCover.center_dist_le_four hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => hMuLeK s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at hWitness h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) hSigmaNonneg
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le hLogProductNonneg
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.hull2
    obtain ⟨Φ, hlip, hPhiSpec⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, diagonalCost, TensorValuation.comap_d] at hlt; linarith)
    obtain ⟨hst, productConfig⟩ := hs h hh G i Φ hlip hPhiSpec
    exact (add_le_add (val_le_entropy_bound G hg L τ μ hμ (fun s => Φ (cellCenter s)) (fun j => Φ (edgeMidpoint j))
      (fun s l => i (target (leadingCoefficientSpace s) l)) (fun e => i (boundaryTarget (coarsenBoundary e))) (fun s => hσ (leadingCoefficientSpace s))
      (fun s l => (hlip _ _ (GridCover.abs_cellCenter_coord_le s) (GridCover.abs_edgePoint_coord_le _)).trans
        (GridCover.cellCenter_edgePoint_l1_dist s l).le) hst productConfig)
      (mul_le_mul_of_nonneg_left (GridCover.diagonal_sum_le_eight_mul_sqrt_two hm _ hd) hLogProductNonneg)).trans_eq (by ring)

end TensorWordExpansion

end AuxiliaryTheory
