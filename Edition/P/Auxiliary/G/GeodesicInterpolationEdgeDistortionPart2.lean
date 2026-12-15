/- Reading edition
Bounds distances from geodesic interpolation points in valued spaces, then combines these
estimates to show grid embeddings with small distortion yield small total edge error for
large grids.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2
public import P.Auxiliary.G.GeodesicInterpolationInterfacePart2
import P.Auxiliary.G.GridDistortionComponentSumBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion


theorem dist_geodesic_sq_le2 {P : Type} (G : GeodesicValuation P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.interp z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.interp_spec z c t ⟨ht.1.le, ht.2⟩
  have h := G.dist_sq_le_of_segment ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.d_comm c p] at h
  have h3 := G.d_triangle z p c
  have h4 := G.d_triangle p z c
  rw [G.d_comm p z] at h4
  have h5 := G.d_nonneg z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

private theorem dist_geodesic_le_linear {P : Type} (G : GeodesicValuation P) (z c p : P) {t η ρ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (hRhoLeTwo2 : ρ ≤ 2) :
    G.d (G.interp z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := dist_geodesic_sq_le2 G z c p ht hp
  have hTPos : 0 < t := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.d_triangle z p c]
  have hRhoNonneg : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have hUMulEtaEqThreeDelta : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le hRhoNonneg) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

private theorem sum_cell_geodesic_error_le {P : Type} (G : GeodesicValuation P) {m h : ℕ} {ι : ExtendedGridPoint m → P} {Φ : EuclideanPlane → P}
    {κ η : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : CellGrid.IsLipschitzOnSquare G.toTensorValuation Φ)
    (hι : CellGrid.ControlledApprox G.toTensorValuation ι Φ κ) :
    ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, G.d (G.interp (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l))
        (1 / (2 * m * h : ℕ))) (Φ (edgeMidpoint (cellEdge s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ => sum_le_sum fun l _ => dist_geodesic_le_linear G _ _ _ ht
    (hΦ.dist_cellCenter_edgeMidpoint_le s l) hη (hι.abs_dist_cellCenter_target_sub_one_le s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.sum_componentEntropy_le (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [CellGrid.componentEntropy] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

theorem eventually_grid_geodesic_error_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicValuation P) (ι : ExtendedGridPoint m → P) (Φ : EuclideanPlane → P),
      (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (extendedGridEmbedding p)| ≤ κ) →
      ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, G.d (G.interp (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l))
          (1 / (2 * m * h : ℕ))) (Φ (edgeMidpoint (cellEdge s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : Compatibility (2 * m * h), G.d (Φ (edgeMidpoint (boundaryEdge e))) (ι (boundaryTarget (coarsenBoundary e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_cell_geodesic_error_le G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (CellGrid.ControlledApprox.dist_boundary_target_le (F := G.toTensorValuation) hι e).trans (by linarith)

end TensorWordExpansion

end AuxiliaryTheory
