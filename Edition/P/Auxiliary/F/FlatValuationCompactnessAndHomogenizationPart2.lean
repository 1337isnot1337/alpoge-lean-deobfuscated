/- Reading edition
Studies the space of flat valuations, proving extensionality, convexity, translation
invariance and compactness, closedness of homogeneity and asymptotic monotonicity
conditions, homogeneous minorants from local isometries, and existence of minimal
elements.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFrameworkPart2
public import P.Auxiliary.V.ValuationRestrictionAndConvexityPart2
public import P.Auxiliary.V.ValuationDistanceComparisonInequalitiesPart2
public import P.Auxiliary.S.SubmodularGValueInequalitiesPart2
import P.Auxiliary.R.RescaledValuationBlowUpLimitPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem TensorValuation.exists_homogeneous_flat_of_isometry {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H) (c : EuclideanPlane)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F.AsympMonotone O) ∧
      ∀ x : LabeledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact TangentValuation.exists_homogeneous_flat_le G hH hc hι

private theorem convex_bdd_above_le {f : EuclideanPlane → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : EuclideanPlane) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have hAffineEq : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [hAffineEq, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem convexOn_val (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane => F.val (mkLabeled T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.toTensorValuation.isBetweenAt_of_affine T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.distEq, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem val_translate (x : LabeledTensor EuclideanPlane) (c : EuclideanPlane) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : EuclideanPlane → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.convexOn_val x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.logFormatSize := fun c =>
    F.val_le_of_ball (x := { x with y := fun v => x.y v + c }) x.bound_self c (by positivity) fun v => by
      rw [F.distEq, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((convex_bdd_above_le hφ hB c 0).antisymm (convex_bdd_above_le hφ hB 0 c)).trans h0

theorem continuous_val2 (x : LabeledTensor EuclideanPlane) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem compactSpace_flat : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := TensorValuation.exists_ultralimit 𝒰 (fun G : Flat => G.toTensorValuation) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.distEq p q).le⟩
  have hDEqDist : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensorValuation.tendsto_d hlim p q)
      (tendsto_const_nhds.congr fun G => (G.distEq p q).symm)
  refine ⟨⟨F, hDEqDist⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := compactSpace_flat

theorem exists_flat_of_similarity (f : EuclideanPlane → EuclideanPlane) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : LabeledTensor EuclideanPlane, c * G.val x = (F.comap2 f).val x) ∧ ∀ O, F.AsympMonotone O → G.AsympMonotone O := by
  refine ⟨⟨(F.comap2 f).scale_transfer_props c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => TensorValuation.AsympMonotone.scale_transfer_props (h.comap2 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [TensorValuation.scale_d, TensorValuation.comap_d, F.distEq, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem exists_homogeneous_flat_below : ∃ G : Flat, G.PositivelyHomogeneous ∧ G.ImportedBelow F.toTensorValuation ∧ ∀ O, F.AsympMonotone O → G.AsympMonotone O := by
  obtain ⟨G, hG, hGSpec, hle⟩ := TensorValuation.exists_homogeneous_flat_of_isometry F.toTensorValuation id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.distEq p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, hGSpec⟩

end Flat

theorem isClosed_asymp_monotone (O : GrowthClass) : IsClosed {F : Flat | F.AsympMonotone O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 hT0 h
  exact closure_minimal (t := {G : Flat | G.val (mkLabeled S y) ≤ G.val (mkLabeled T y)})
    (fun G (hG : G.AsympMonotone O) => hG S T y hS hT hS0 hT0 h)
    (isClosed_le (Flat.continuous_val2 _) (Flat.continuous_val2 _)) hF

theorem isClosed_positively_homogeneous : IsClosed {F : Flat | F.PositivelyHomogeneous} := by
  simp only [Flat.PositivelyHomogeneous, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.continuous_val2 _) (continuous_const.mul (Flat.continuous_val2 x))

private theorem isClosed_imported_below (F : Flat) : IsClosed {G : Flat | G.ImportedBelow F.toTensorValuation} := by
  simp only [TensorValuation.ImportedBelow, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_val2 x) continuous_const

theorem exists_minimal_flat {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.ImportedBelow F.toTensorValuation → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hcSubset hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.ImportedBelow z.toTensorValuation})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, hcSubset z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (isClosed_imported_below _)).isCompact)
      fun z => hK.inter (isClosed_imported_below _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG hFLeG => Flat.ext (funext fun x => (hFLeG x).antisymm (hF.2 hG hFLeG x))⟩

private theorem imported_below_of_unit_ball_le {F G : Flat} (hF : F.PositivelyHomogeneous) (hG : G.PositivelyHomogeneous)
    (h : ∀ l : LabeledTensor EuclideanPlane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.ImportedBelow F.toTensorValuation := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem MinimalFlatLiouvilleData.exists_finite_tests_for_lower_bound (C : MinimalFlatLiouvilleData) (x : LabeledTensor EuclideanPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (LabeledTensor EuclideanPlane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have hClosed : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_val2 x) continuous_const)
  let I := {p : List (LabeledTensor EuclideanPlane) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := hClosed.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.continuous_val2 l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, hGAtX⟩ hGInter => by
      have hGValLe : G.val x ≤ C.F.val x - ε := hGAtX
      rw [Set.mem_iInter] at hGInter
      rw [C.minimal G hG (imported_below_of_unit_ball_le (C.of_le_const_level _ C.mem) (C.of_le_const_level _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          hGInter ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at hGValLe
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end AuxiliaryTheory
