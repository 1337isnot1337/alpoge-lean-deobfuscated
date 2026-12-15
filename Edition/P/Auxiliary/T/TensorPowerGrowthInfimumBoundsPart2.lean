/- Reading edition
Proves label cost bounds for products of tensor powers and lower bounds for a constrained
growth value under deformed convex hulls of node points, then combines them into infimum
comparisons.
-/

module

public import P.Auxiliary.G.GradedTensorPowersAndGrowthGeometryPart3
import P.Auxiliary.L.LabelAttachmentCostBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : StructuralData B Z W V X} {y : V → EuclideanPlane}
  (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y) {D : PlanarGrowthData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include h0 hy hD

theorem tensor_power_product_estimate (hR : ∀ b, D.nodePoints b ⊆ labelHull y) (N n : ℕ) :
    HasLabelCostBound F.toTensorValuation ((T.scale2 N).tensor2 (T.scale2 n)) y D.node D.pos
      ((N + n) * constrainedValue F T y fun b => convexHull ℝ (D.nodePoints b)) fun b => halfSupportIntegral2 (D.nodePoints b) := by
  have hB : IsConvexBodyFamily (labelHull y) fun b => convexHull ℝ (D.nodePoints b) := fun b =>
    ⟨(node_positions_nonempty hD b).convexHull, (node_positions_finite D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, hPsiSpec⟩ := exists_constrained_minimizer F h0 hy hB
  have hN := TensorPowers.tensorPow_ne_zero h0 N
  have hn := TensorPowers.tensorPow_ne_zero h0 n
  have := IsAdmissibleExtension.evaluation_bound F hy hψ (tensor_ne_zero hN hn) (labelInHull y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, hPsiSpec, ← add_mul, halfPerimeter_convexHull (node_positions_finite D _).isBounded] at this
  exact this

theorem deformed_hull_infimum_lower_bound (hγ : 0 < γ₀) {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K)
    (hNodeSubset : ∀ b, D.nodePoints b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hKappaSumLe : κ * ∑ b, halfSupportIntegral2 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (K' b)) →
      constrainedValue F T y K + θ ≤ constrainedValue F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    constrainedValue F T y K - κ * δ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
      constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b) := by
  obtain ⟨hK', hsub⟩ := admissible_hulls_of_finite_subsets hK (deformed_positions_finite D t) (deformed_positions_nonempty hD hγ t) fun b =>
    (deformed_positions_subset_hull hD ht b).trans (convexHull_min (hNodeSubset b) (hK b).2.2.1)
  have hd : ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
      ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ (D.interpolatedPoints t b))) :=
    sum_le_sum fun b _ => by
      rw [halfPerimeter_convexHull (deformed_positions_finite D t b).isBounded]
      linarith [halfPerimeter_mono (hNodeSubset b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ (D.interpolatedPoints t b)))
  · have h1 : ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ (D.interpolatedPoints t b))) ≤ ∑ b, halfSupportIntegral2 (K b) :=
      sum_le_sum fun b _ => by linarith [halfPerimeter_nonneg (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [constrained_value_antitone F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem growth_infimum_comparison [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.nodePoints b ⊆ labelHull y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (hFlatBound4 : Flat.halfSupportIntegral y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W) ≤
      F.val (mkLabeled (T.exposeGrades D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
        constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (constrainedValue F T y fun b => convexHull ℝ (D.nodePoints b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.halfSupportIntegral y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, hActionAux, hActionSpec⟩ :=
    exists_tensor_power_growth_witness F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hMultipleEstimate := graded_action_add_val_le F hD (T.scale2 (q * r * m)) (T.scale2 (r * m)) (TensorPowers.tensorPow_ne_zero h0 _) y
    (extended_half_support_le hD hR) t hact (tensor_power_product_estimate F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (hFlatBound4.trans (mul_le_mul_of_nonneg_left (hD.hGammaLower i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := hActionAux i
      rw [hc]
      push_cast at *
      linarith
  have := mul_val_le_power_node_val F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at hMultipleEstimate
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem le_infimum_of_all_node_bounds [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane),
      Function.Surjective node →
      s + (∑ b, halfSupportIntegral2 (nodePositions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mkLabeled (T.exposeGrades node) (Sum.elim y pos))) : s ≤ constrainedValue F T y fun _ => labelHull y := by
  obtain ⟨K, hK, hKEq, hKApprox⟩ := exists_optimal_family_with_gap F h0 hy
  rw [← hKEq]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := exists_uniform_growth_data K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.halfSupportIntegral y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, hThetaSpec⟩ := hKApprox (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, halfSupportIntegral2 (K b) := sum_nonneg fun b _ => halfPerimeter_nonneg (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, halfSupportIntegral2 (K b)) / θ)
  have hQPos : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, hSApprox⟩ := exists_finite_hull_approximation F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, hDSubsetSpec⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.nodePoints b ⊆ K b := fun b => (hDSubsetSpec b).2
  have hP := constrained_value_antitone F h0 hy (admissible_hulls_of_finite_subsets hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (admissible_hulls_of_finite_subsets hK (node_positions_finite D) (node_positions_nonempty hD) hR).1 fun b => convexHull_mono (hDSubsetSpec b).1
  have := growth_infimum_comparison F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 hQPos)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ hQPos.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.jet_block_map_eq_top) (deformed_hull_infimum_lower_bound F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ hQPos]; linarith [(div_lt_iff₀ hθ).1 hq]) hThetaSpec)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans hSApprox) (by positivity : (0 : ℝ) ≤ q + 1)]

end AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
