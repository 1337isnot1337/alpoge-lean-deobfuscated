/- Reading edition
Lifts affine projection through local sections to extend holomorphic slice data to an open
neighborhood with a factor three bound on weighted fiber sums.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace extend_by_slice_projection

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open Hyperbolic2 (ComplexVec)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : ComplexVec (n + 1)) : ComplexVec (n + 1) := affineGraph a (Fin.tail z)

def IsLocalProjectionLift (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.IsLocalSection O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def exists_complement_lift (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (x : Y) : Y :=
  if h : ∃ y, IsLocalProjectionLift C a x y then h.choose else x

lemma local_section_inter_open {C : MeasuredChart Y (n + 1)} {O O' : Set (ComplexVec (n + 1))} {σ : ComplexVec (n + 1) → Y}
    (h : C.IsLocalSection O σ) (hOpen47 : IsOpen O') : C.IsLocalSection (O ∩ O') σ :=
  ⟨h.1.inter hOpen47, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma lifted_projection_eq_section {C : MeasuredChart Y (n + 1)} (hG : C.ChartProperties) (a : ComplexVec (n + 1)) {x : Y}
    {O : Set (ComplexVec (n + 1))} {σ : ComplexVec (n + 1) → Y} (hs : C.IsLocalSection O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    exists_complement_lift C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, IsLocalProjectionLift C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', hFirst, h2', hTLe, hRest⟩ := hex.choose_spec
  have hr : exists_complement_lift C a x = hex.choose := by simp only [exists_complement_lift, hex, ↓reduceDIte]
  rw [hr, ← hRest]
  have hInterSection : C.IsLocalSection (O' ∩ O) σ := by rw [inter_comm]; exact local_section_inter_open hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (local_section_inter_open hs' hs.1) hInterSection (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨hFirst, h1⟩, hTLe.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma lifted_projection_apply_section {C : MeasuredChart Y (n + 1)} (hG : C.ChartProperties) (a : ComplexVec (n + 1))
    {O : Set (ComplexVec (n + 1))} {σ : ComplexVec (n + 1) → Y} (hs : C.IsLocalSection O σ) (hc : Convex ℝ O)
    {ξ : ComplexVec (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : exists_complement_lift C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := lifted_projection_eq_section hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma continuous_proj2 (hS : AffineGraphEstimates) (a : ComplexVec (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : ComplexVec (n + 1) =>
      Fin.tail z)

lemma differentiableAt_tail (z : ComplexVec (n + 1)) :
    DifferentiableAt ℂ (fun ξ : ComplexVec (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def projectionNeighborhood (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (φ : Y → ℝ) : Set (ComplexVec (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (exists_complement_lift C a x) < φ x + 1}

lemma lifted_projection_fixed_on_slice {C : MeasuredChart Y (n + 1)} (hC : C.Good) (hG : C.ChartProperties) (hS : AffineGraphEstimates)
    (a : ComplexVec (n + 1)) {x : Y} (hx : x ∈ C.domain4) (hl : affineGraphEquation a (C.p x) = 0) : exists_complement_lift C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, hSplit28⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (hSplit28.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, lifted_projection_apply_section hG a (hSplit28.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma mem_projection_neighborhood_of_slice {C : MeasuredChart Y (n + 1)} (hC : C.Good) (hG : C.ChartProperties) (hS : AffineGraphEstimates)
    (a : ComplexVec (n + 1)) (φ : Y → ℝ) {z : ComplexVec (n + 1)} (hz : z ∈ C.base) (hl : affineGraphEquation a z = 0) :
    z ∈ projectionNeighborhood C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.domain4 := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [lifted_projection_fixed_on_slice hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma isOpen_projection_neighborhood {C : MeasuredChart Y (n + 1)} (hC : C.Good) (hG : C.ChartProperties) (hS : AffineGraphEstimates)
    (a : ComplexVec (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.domain4) : IsOpen (projectionNeighborhood C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, hSplit28⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := continuous_proj2 hS a
  have hCenterMem5 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := hSplit28.1 i
    have hContOnBall : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := hContOnBall.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (hContOnBall.continuousAt (isOpen_ball.mem_nhds hCenterMem5)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [lifted_projection_apply_section hG a hs (convex_ball _ _) hz hCenterMem5] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ hMaxLeExp
  have hXiMemBall : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have hProjBall : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (hSplit28.2 ξ hXiMemBall).surjOn hx
    rw [lifted_projection_apply_section hG a (hSplit28.1 i) (convex_ball _ _) hXiMemBall hProjBall]
    exact hMaxLeExp i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma weighted_norm_sq_le_three_mul {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma holomorphic_criterion {C : MeasuredChart Y (n + 1)} (hC : C.Good) (hG : C.ChartProperties) (hS : AffineGraphEstimates) (a : ComplexVec (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.HolomorphicOnSlice a f) :
    (C.restrict2 (projectionNeighborhood C a φ)).IsRegularAlong fun x => f (exists_complement_lift C a x) := by
  intro x hx
  change C.p x ∈ projectionNeighborhood C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (exists_complement_lift C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, hSplit28⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hCenterMem5 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (hSplit28.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := hSplit28.1 i
  have hSecEqSigma : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.hAddition3 _ _ hs).2 z hz
  have hCompEventuallyEq : ((fun x => f (exists_complement_lift C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (affineGraph a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have hOpen47 : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (continuous_proj2 hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hCenterMem5)
    filter_upwards [hSecEqSigma, hO, hOpen47] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, lifted_projection_apply_section hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : ComplexVec (n + 1) => f (σ i (affineGraph a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (affineGraph a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ affineGraph a ⁻¹' ball (proj a z) ρ := hCenterMem5
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (differentiableAt_tail z)
  exact hdiff.congr_of_eventuallyEq hCompEventuallyEq

lemma fiber_tsum_weight_projection_le {C : MeasuredChart Y (n + 1)} (hC : C.Good) (hG : C.ChartProperties) (a : ComplexVec (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : ComplexVec (n + 1)} (hzMem32 : z ∈ projectionNeighborhood C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (exists_complement_lift C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {affineGraph a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := hzMem32
  obtain ⟨d, σ, hSplit28⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hCenterMem5 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hMapsFiber : ∀ x : C.p ⁻¹' {z}, exists_complement_lift C a x.1 ∈ C.p ⁻¹' {affineGraph a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (hSplit28.2 z hz).surjOn hx
    rw [lifted_projection_apply_section hG a (hSplit28.1 i) (convex_ball _ _) hz hCenterMem5]
    exact (hSplit28.1 i).2.2.2 _ hCenterMem5
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {affineGraph a (Fin.tail z)} := fun x => ⟨exists_complement_lift C a x.1, hMapsFiber x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (hSplit28.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (hSplit28.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [lifted_projection_apply_section hG a (hSplit28.1 i) (convex_ball _ _) hz hCenterMem5,
        lifted_projection_apply_section hG a (hSplit28.1 j) (convex_ball _ _) hz hCenterMem5] at this
    have hij : i = j := (hSplit28.2 _ hCenterMem5).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (exists_complement_lift C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => weighted_norm_sq_le_three_mul φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {affineGraph a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end extend_by_slice_projection

theorem extend_by_slice_projection : BaseComparisonStep := by
  intro hGermProp hS n Y _ _ C a φ f hC hφ hf
  have hG : C.ChartProperties := hGermProp.germ (n + 1) Y C hC
  refine ⟨extend_by_slice_projection.projectionNeighborhood C a φ, fun x => f (extend_by_slice_projection.exists_complement_lift C a x),
    extend_by_slice_projection.isOpen_projection_neighborhood hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => extend_by_slice_projection.mem_projection_neighborhood_of_slice hC hG hS a φ hz hl, extend_by_slice_projection.holomorphic_criterion hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => extend_by_slice_projection.fiber_tsum_weight_projection_le hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [extend_by_slice_projection.lifted_projection_fixed_on_slice hC hG hS a hx hl]

end ArithmeticCore.MilnorWood2.TensorValuationExtension
