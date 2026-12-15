/- Reading edition
Combines placement estimates, integral drop bounds and integer log approximations to show
that tensor powers of a growth model admit decorations with prescribed cluster entropy and
valuation lower bounds.
-/

module

public import P.Auxiliary.I.InterpolatedGrowthPositionsAndDropPart2
public import P.Auxiliary.G.GrowthModelTensorPowerContractionPart2
public import P.Auxiliary.S.SegmentDistanceAndLogApproximationPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiniteAction
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : PlanarGrowthData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}
  (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

def regionGrowthPlacement (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, position_mem_region hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.selectedPoint j), position_mem_region hR _⟩) fun j => ⟨D.position2 j, segment_endpoint_mem_region hD hc hR j⟩))

theorem coe_region_growth_placement (y : V → R) : Subtype.val ∘ regionGrowthPlacement hD hc hR y = D.extendedPositions (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_fiber_val_le_add_segment_dist (hG : 0 < G) (ψ : GradedValuation (R ⊕ D.J) B G) {F' : TensorValuation (R ⊕ D.J)}
    (hF' : ψ.ExtendsTensorValuation F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.comap2 .inl).I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // growthLabelNode D h = b} => Sum.map (regionGrowthPlacement hD hc hR y) id (growthLabelVertex D h)) +
        ∑ j, F'.d (.inr j) (.inl (regionLabelPosition hD hc hR t (.inr j))) := by
  let f : GrowthLabelIndex D → R ⊕ D.J := fun h => Sum.map (regionGrowthPlacement hD hc hR y) id (growthLabelVertex D h)
  let g : GrowthLabelIndex D → R ⊕ D.J := fun h => .inl (regionLabelPosition hD hc hR t h)
  have key : ∀ b, ((ψ.comap2 .inl).I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) ≤
      (ψ.I b fun h : {h // growthLabelNode D h = b} => f h) + ∑ h : {h // growthLabelNode D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.nodeCost_le_add_sum_dist hG hF' b (fun h : {h // growthLabelNode D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (growthLabelNode D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, growthLabelVertex, regionGrowthPlacement, regionLabelPosition, fiberSumTensor, TensorValuation.d_self]

include hD in
theorem total_integral_drop_le_weighted_sum (t : D.J → Set.Icc (0 : ℝ) 1) :
    totalIntegralDrop D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [totalIntegralDrop, ← Finset.sum_fiberwise univ D.segmentNode fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {ExtendedLabel Db : Type} {Dc : D.J → Type} [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem exists_growth_model_val_bound (hG : 0 < G) {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hLamNonneg3 : Real.log (Fintype.card ExtendedLabel) = lam) (hM : Real.log (Fintype.card Db) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.segmentLength j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (hMBound12 : ∀ j, ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : GradedValuation (R ⊕ D.J) B G) (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, halfSupportIntegral2 (D.nodePoints b) + M * ∑ j, D.segmentLength j +
        ((ψ.comap2 .inl).val T y + lam * ∑ b, symmetricTowerExcess hD hc hR (ψ.comap2 .inl) t b) -
        κ * totalIntegralDrop D (fun j => t j) -
        ρ * ∑ j, (D.segmentLength j + lam) ≤ ψ.val (extendGradedFamily D ExtendedLabel Db Dc T) (Sum.map (regionGrowthPlacement hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_tensorValuation_of_point hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlane) q := fun p q => by
    rw [← TensorValuation.comap_d F' Sum.inl p q, show F'.comap2 Sum.inl = F.comap2 Subtype.val from
      TensorValuation.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), TensorValuation.comap_d, F.distEq]
  have hl : 0 ≤ lam := by rw [← hLamNonneg3]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => exists_jointly_surjective_system F' (.inl (regionGrowthPlacement hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (regionGrowthPlacement hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.segmentPoint j s, hc.lineMap_mem (position_mem_region hR _) (segment_endpoint_mem_region hD hc hR j) s.2⟩)
    (hD.residueCount_pos2 j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg2 j)) hρ.le hl (hMBound12 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := growth_model_val_lower_bound D ExtendedLabel Db Dc hG ψ hF' h0 (Sum.map (regionGrowthPlacement hD hc hR y) id)
  have hEstimateAtYT := sum_fiber_val_le_add_segment_dist hD hc hR hG ψ hF' y t
  have hOneSubKappaMulLe := mul_le_mul_of_nonneg_left (total_integral_drop_le_weighted_sum hD t) (sub_nonneg.2 hκ)
  rw [hLamNonneg3, hM] at hobj
  simp only [symmetricTowerExcess, totalIntegralDrop, regionLabelPosition, fiberSumTensor, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj hEstimateAtYT hOneSubKappaMulLe ⊢
  have e : (ψ.comap2 .inl).val T y = ψ.val T fun v => .inl (regionGrowthPlacement hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left hEstimateAtYT hl]

theorem exists_growth_dimensions (hD : D.Good ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.segmentLength j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.segmentLength j := by
  have hEventuallyLeLog : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, hMLogBound⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    hEventuallyLeLog (ρ + lam * (D.segmentLength j / (4 * ρ) + 1 / 2))).and (eventually_log_nat_approx_shift hρ))).exists
  choose d hd using fun j => hMLogBound ((lam - κ) * D.γ j / D.segmentLength j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg2 j)) (hD.residueCount_pos2 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section coordinate_product
variable {n : ℕ} (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
  (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ) (x₀ : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p)

private theorem log_card_fin_fun2 (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_contraction_node_cost : ∑ b, (contractionDataOfTensorPower u θ φ x₀).nodeEntropy b =
    n * (Real.log (Fintype.card ExtendedLabel) * ∑ b, halfSupportIntegral2 (D.nodePoints b) +
      Real.log (Fintype.card Db) * ∑ j, D.segmentLength j) := by
  have h : ∀ b, (contractionDataOfTensorPower u θ φ x₀).nodeEntropy b = n * (Real.log (Fintype.card ExtendedLabel) * halfSupportIntegral2 (D.nodePoints b) +
      Real.log (Fintype.card Db) * ∑ j with D.segmentNode j = b, D.segmentLength j) := fun b => by
    dsimp only [Decoration.nodeEntropy, contractionDataOfTensorPower]
    rw [log_card_fin_fun2, log_card_fin_fun2]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem contraction_cluster_lower_bound (hD : D.Good ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card Db) + (Real.log (Fintype.card ExtendedLabel) - κ) * D.γ j / D.segmentLength j) (i : D.C) :
    κ * n * D.clusterWeight i ≤ (contractionDataOfTensorPower u θ φ x₀).componentEntropy i := by
  dsimp only [Decoration.componentEntropy, contractionDataOfTensorPower]
  rw [log_card_fin_fun2, log_card_fin_fun2, PlanarGrowthData.clusterWeight, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_fin_fun2]
  have hL := hD.residueCount_pos2 j
  have h1 : D.segmentLength j * Real.log (Fintype.card (Dc j)) ≤
      D.segmentLength j * Real.log (Fintype.card Db) + (Real.log (Fintype.card ExtendedLabel) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end coordinate_product

theorem growth_le_half_support_integral (y : V → EuclideanPlane) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → labelHull y) :
    F.g (Subtype.val ∘ y') ≤ Flat.halfSupportIntegral y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => isEmptyElim u, zero_div]
    exact halfSupport_nonneg y
  · refine (F.g_le_half_support_integral _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, ← halfPerimeter_convexHull hb]
    exact halfPerimeter_mono (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem exists_tensor_pow_growth_contraction {T : StructuralData B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
    (hD : D.Good ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.nodePoints b ⊆ labelHull y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y)),
      IsAdmissibleExtension F (fun b => convexHull ℝ (D.interpolatedPoints (fun j => t j) b)) ψ →
        e₀ + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T (labelInHull y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : Decoration D (Fin n → Z) (Fin n → W), t.weightedLabelSum (T.scale2 n) ≠ 0 ∧
      (∀ i, κ * n * D.clusterWeight i ≤ t.componentEntropy i) ∧
      ∑ b, t.nodeEntropy b + n * (e₀ - ε') ≤ F.val (mkLabeled (t.weightedLabelSum (T.scale2 n)) (D.extendedPositions y)) := by
  have hc : Convex ℝ (labelHull y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hNonzero
    rw [not_nonempty_iff] at hNonzero
    have : Flat.halfSupportIntegral y = 0 := by simp [Flat.halfSupportIntegral]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    exists_uniform_excess_penalty F hD hc hR hγ hy T (labelInHull y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, hLPos, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨hKappaLeLogL, hEllZeroLeLog⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, hRhoMulSumLt⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.segmentLength j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_growth_dimensions hD hKappaLeLogL hρ
  have : Nonempty (Fin l) := ⟨⟨0, hLPos⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hPsiSpec⟩ := exists_functional_of_marginal_bound F.toTensorValuation Subtype.val hy
    (fun V' _ _ y' => growth_le_half_support_integral F y V' y') (labelInHull y v₀)
    (growth_model_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (regionGrowthPlacement hD hc hR (labelInHull y)) id)
    (Real.log l * ∑ b, halfSupportIntegral2 (D.nodePoints b) + Real.log m * ∑ j, D.segmentLength j + (e₀ - ε')) (by
      intro n u θ φ hn hφ hNonzero
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 hNonzero
      rw [funext (contract_growth_model_tensor_pow T (regionGrowthPlacement hD hc hR (labelInHull y)) u θ hφ x₀)] at hNonzero ⊢
      refine ((F.val_le_of_factorization Sum.inl _ ((contractionDataOfTensorPower u θ φ x₀).weightedLabelSum (T.scale2 n)) (fun _ _ => 1)
        (contractionFiberMap u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (mkLabeled _ p))
        (coe_region_growth_placement hD hc hR (labelInHull y)))).trans ((hcon n hn (contractionDataOfTensorPower u θ φ x₀)
        (fun h => hNonzero (by rw [h]; rfl)) fun i => contraction_cluster_lower_bound u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [sum_contraction_node_cost]
      simp only [Fintype.card_fin]
      ring)
  have hPsiInlSpec : (ψ.comap2 Sum.inl).ExtendsTensorValuation F.toTensorValuation Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := exists_growth_model_val_bound F hD hc hR hy h0 (labelInHull y) (ExtendedLabel := Fin l) (Db := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hKappaLeLogL hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.comap2 Sum.inl) hPsiInlSpec, mul_le_mul_of_nonneg_right hEllZeroLeLog
    (sum_nonneg fun b (_ : b ∈ univ) => valuation_excess_nonneg F hD hc hR hγ hPsiInlSpec t b)]

theorem tensor_pow_tensor_pow_apply (T : StructuralData B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.scale2 q).scale2 n z w x = T.scale2 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [StructuralData.scale2]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end AuxiliaryTheory.PlanarValuation.FiniteAction
