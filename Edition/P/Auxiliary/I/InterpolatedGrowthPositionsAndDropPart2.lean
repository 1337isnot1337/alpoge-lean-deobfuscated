/- Reading edition
Defines interpolated label positions along growth segments, proves they stay in a convex
region, controls total integral drop continuously, and extracts a uniform multiplier
absorbing tower excess terms.
-/

module

public import P.Auxiliary.C.ConstrainedHullValuationMinimizersPart2
public import P.Auxiliary.P.PlanarGrowthModelLabellingPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiniteAction
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : PlanarGrowthData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}

def fiberSumTensor (D : PlanarGrowthData B) (t : D.J → ℝ) : GrowthLabelIndex D → EuclideanPlane :=
  Sum.elim (fun a => D.pos a) fun j => D.segmentPoint j (t j)

theorem label_points_eq_interpolated_points (t : D.J → ℝ) (b : B) : nodePositions (growthLabelNode D) (fiberSumTensor D t) b = D.interpolatedPoints t b := by
  ext x
  simp [nodePositions, fiberSumTensor, growthLabelNode, PlanarGrowthData.interpolatedPoints, PlanarGrowthData.segmentNode, Sum.exists, and_assoc]

theorem interpolated_integral_eq_fiber (t : D.J → ℝ) (b : B) :
    halfSupportIntegral2 (D.interpolatedPoints t b) = Flat.halfSupportIntegral fun h : {h // growthLabelNode D h = b} => fiberSumTensor D t h := by
  rw [halfSupport_eq_halfPerimeter, ← label_points_eq_interpolated_points, nodePositions, Set.image_eq_range]
  rfl

theorem growth_label_node_surjective (hD : D.Good ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (growthLabelNode D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.jet_block_map_eq_top b
  cases h : D.indexOf a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.hGammaLower i)).ne'
    exact ⟨.inr j, (hD.hNodeOfIndex _ _ (hD.hIndexOfEdge j)).trans (by
      rw [hD.hNodeOfIndex _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

include hR in
theorem position_mem_region (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem segment_endpoint_mem_region (j : D.J) : D.position2 j ∈ R :=
  convexHull_min (hR _) hc (hD.segment_endpoint_mem_region j)

include hD hc hR in
theorem mem_region (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, fiberSumTensor D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact position_mem_region hR a
  · exact hc.lineMap_mem (position_mem_region hR _) (segment_endpoint_mem_region hD hc hR j) (t j).2

def regionLabelPosition (t : D.J → Set.Icc (0 : ℝ) 1) (h : GrowthLabelIndex D) : R :=
  ⟨fiberSumTensor D (fun j => t j) h, mem_region hD hc hR t h⟩

def symmetricTowerExcess (ψ : GradedValuation R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) - halfSupportIntegral2 (D.interpolatedPoints (fun j => t j) b)

end mem

def totalIntegralDrop (D : PlanarGrowthData B) (t : D.J → ℝ) : ℝ := ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b))

def shift (D : PlanarGrowthData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (fiberSumTensor D t h) (fiberSumTensor D t' h)

theorem continuous_shift_left (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem integral_sub_le_pi_mul_shift (t t' : D.J → ℝ) (b : B) :
    |halfSupportIntegral2 (D.interpolatedPoints t b) - halfSupportIntegral2 (D.interpolatedPoints t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (fiberSumTensor D t h) (fiberSumTensor D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [interpolated_integral_eq_fiber, interpolated_integral_eq_fiber, abs_sub_le_iff]
  constructor
  · linarith [halfSupport_le_of_close _ _ h0 fun h : {h // growthLabelNode D h = b} => hle h.1]
  · linarith [halfSupport_le_of_close _ _ h0 fun h : {h // growthLabelNode D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem continuous_interpolated_integral (b : B) : Continuous fun t : D.J → ℝ => halfSupportIntegral2 (D.interpolatedPoints t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => integral_sub_le_pi_mul_shift t t' b) ?_
  simpa [shift] using ((continuous_shift_left (D := D) t').tendsto t').const_mul Real.pi

theorem continuous_total_integral_drop : Continuous (totalIntegralDrop D) := by
  unfold totalIntegralDrop
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (continuous_interpolated_integral b)

theorem total_integral_drop_le_original (t : D.J → ℝ) : totalIntegralDrop D t ≤ ∑ b, halfSupportIntegral2 (D.nodePoints b) := by
  unfold totalIntegralDrop
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [interpolated_integral_eq_fiber]; exact halfSupport_nonneg _)

variable (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

theorem valuation_excess_nonneg (hγ : 0 < γ₀) {ψ : GradedValuation R B G} (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ symmetricTowerExcess hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := growth_label_node_surjective hD hγ b
  have : Nonempty {h // growthLabelNode D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.g_le_nodeCost (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h)
  rw [TensorValuation.comap_g, Flat.g_eq_half_support_integral] at h1
  rw [symmetricTowerExcess, interpolated_integral_eq_fiber]
  exact sub_nonneg.2 h1

theorem fiber_valuation_le_add_shift (hG : 0 < G) {ψ : GradedValuation R B G} (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t' h) ≤
      (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.nodeCost_le_add_sum_dist hG (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) (fun h => regionLabelPosition hD hc hR t' h)
  simp only [TensorValuation.comap_d, F.distEq] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => growthLabelNode D h = b)
    (by simp) fun h => dist (fiberSumTensor D (fun j => t j) h) (fiberSumTensor D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem exists_uniform_excess_penalty (hγ : 0 < γ₀) (hG : 0 < G) (T : StructuralData B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation R B G),
      IsAdmissibleExtension F (fun b => convexHull ℝ (D.interpolatedPoints (fun j => t j) b)) ψ →
        e₀ + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation R B G),
      ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id →
        e₀ - η + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, symmetricTowerExcess hD hc hR ψ t b := by
  by_contra hNonzero
  push_neg at hNonzero
  choose phiSeq psiAux hψs hlt using hNonzero
  set C := e₀ + κ * ∑ b, halfSupportIntegral2 (D.nodePoints b) with hCEq
  have hExcessSumNonneg n : 0 ≤ ∑ b, symmetricTowerExcess hD hc hR (psiAux n) (phiSeq n) b :=
    sum_nonneg fun b _ => valuation_excess_nonneg F hD hc hR hγ (hψs n) (phiSeq n) b
  have hScaledExcessSumLt (n : ℕ) : (n : ℝ) * ∑ b, symmetricTowerExcess hD hc hR (psiAux n) (phiSeq n) b < C := by
    linarith [hlt n, (psiAux n).nonneg2 T y, hCEq,
      mul_le_mul_of_nonneg_left (total_integral_drop_le_original (D := D) fun j => (phiSeq n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := GradedValuation.exists_ultralimit2 hG 𝒰 psiAux
  obtain ⟨t', -, hMapLeNhds⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map phiSeq 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (phiSeq n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp hMapLeNhds
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have hSubtypeCompEq b : nodePositions (growthLabelNode D) (Subtype.val ∘ regionLabelPosition hD hc hR t') b = D.interpolatedPoints (fun j => t' j) b :=
    label_points_eq_interpolated_points _ b
  have hadm := admissible_of_fiber_hull_bounds F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (growth_label_node_surjective hD hγ)
    (regionLabelPosition hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (psiAux n).I b fun a : {a // growthLabelNode D a = b} => regionLabelPosition hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // growthLabelNode D a = b} => regionLabelPosition hD hc hR t' a)) :=
      (hlim (StructuralData.binaryCopy b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((continuous_interpolated_integral b).tendsto _).comp hts')).add
      (((continuous_shift_left (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← hSubtypeCompEq] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => valuation_excess_nonneg F hD hc hR hγ (hψs n) (phiSeq n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (hScaledExcessSumLt n).le)
    rw [symmetricTowerExcess] at h2
    dsimp only [Function.comp_apply]
    linarith [fiber_valuation_le_add_shift F hD hc hR hG (hψs n) (phiSeq n) t' b]
  simp only [hSubtypeCompEq] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((continuous_total_integral_drop.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (hExcessSumNonneg n)]
  linarith [h t' ψ' hadm]

end AuxiliaryTheory.PlanarValuation.FiniteAction
