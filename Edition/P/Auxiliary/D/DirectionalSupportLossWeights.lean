/- Reading edition
Uses measurable directional maximizers to assign nonnegative weights to pairs of points,
decompose support integral losses by class and bound losses under affine displacement.
-/

module

public import P.Auxiliary.P.PlanarHalfPerimeterFacts
import P.Auxiliary.D.DirectionalProjectionIntegrals

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarSupport2
variable {A B C : Type}

structure IsSupportSelector (pos : A → EuclideanPlane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, directionalProjection θ (pos a) ≤ directionalProjection θ (pos (s θ))
  measurable_coe_real : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_support_selector (pos : A → EuclideanPlane) {T : Set A} (hT : T.Finite) (hNonzero : T.Nonempty) :
    ∃ s, IsSupportSelector pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, directionalProjection θ (pos a) ≤ directionalProjection θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := hNonzero
  clear hNonzero
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have hMeasurableMaxDirections : MeasurableSet {θ | ∀ a' ∈ T, directionalProjection θ (pos a') ≤ directionalProjection θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (PlanarSupport.continuous_projection_angle _) (PlanarSupport.continuous_projection_angle _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, directionalProjection θ (pos a') ≤ directionalProjection θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite hMeasurableMaxDirections measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem IsSupportSelector.support_eq_projection {pos : A → EuclideanPlane} {T : Set A} {s : ℝ → A} (h : IsSupportSelector pos T s) (hT : T.Finite) (θ : ℝ) :
    supportFunction (pos '' T) θ = directionalProjection θ (pos (s θ)) :=
  le_antisymm (PlanarSupport.support_le_of_projection_le ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (PlanarSupport.projection_le_support (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → EuclideanPlane) (indexOf : A → Option C) (indexNode : C → B)

def outsideClass (i : C) : Set A := {a | node a = indexNode i ∧ indexOf a ≠ some i}

def Pair : Type := {j : C × A × A // indexOf j.2.1 = some j.1 ∧ j.2.2 ∈ outsideClass node indexOf indexNode j.1}

variable {node indexOf indexNode}

namespace Pair
variable (j : Pair node indexOf indexNode)

def classIndex : C := j.1.1
def selectedPoint : A := j.1.2.1
def outsidePoint : A := j.1.2.2

theorem selected_class_eq : indexOf j.selectedPoint = some j.classIndex := j.2.1
theorem outside_mem : j.outsidePoint ∈ outsideClass node indexOf indexNode j.classIndex := j.2.2

theorem ext' {j j' : Pair node indexOf indexNode} (hk : j.selectedPoint = j'.selectedPoint) (hx : j.classIndex = j'.classIndex → j.outsidePoint = j'.outsidePoint) : j = j' := by
  have hc : j.classIndex = j'.classIndex := Option.some.inj (j.selected_class_eq.symm.trans (hk ▸ j'.selected_class_eq))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem finite_pairs [Finite A] [Finite C] : Finite (Pair node indexOf indexNode) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def selectionAngles : Set ℝ := {θ | k (node j.selectedPoint) θ = j.selectedPoint ∧ x j.classIndex θ = j.outsidePoint}

def directionalLoss : ℝ → ℝ := (j.selectionAngles k x).indicator fun θ => directionalProjection θ (pos j.selectedPoint) - directionalProjection θ (pos j.outsidePoint)

def lossWeight : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.directionalLoss pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure SupportSelectors (node : A → B) (pos : A → EuclideanPlane) (indexOf : A → Option C) (indexNode : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  hNodeOfIndex : ∀ a i, indexOf a = some i → node a = indexNode i
  top : ∀ b, IsSupportSelector pos {a | node a = b} (k b)
  out : ∀ i, IsSupportSelector pos (outsideClass node indexOf indexNode i) (x i)

namespace SupportSelectors
variable (h : SupportSelectors node pos indexOf indexNode k x)
include h

theorem selected_node_eq (j : Pair node indexOf indexNode) : node j.selectedPoint = indexNode j.classIndex := h.hNodeOfIndex _ _ j.selected_class_eq

theorem directional_loss_nonneg (j : Pair node indexOf indexNode) (θ : ℝ) : 0 ≤ j.directionalLoss pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.selectedPoint)).max θ j.outsidePoint (j.outside_mem.1.trans (h.selected_node_eq j).symm)
  rwa [hθ.1] at this

theorem directional_loss_integrable (j : Pair node indexOf indexNode) :
    IntervalIntegrable (j.directionalLoss pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.selectionAngles k x) := ((h.top _).measurable_coe_real _).inter ((h.out _).measurable_coe_real _)
  have hi : IntervalIntegrable (fun θ => directionalProjection θ (pos j.selectedPoint) - directionalProjection θ (pos j.outsidePoint)) volume 0 (2 * Real.pi) :=
    ((PlanarSupport.continuous_projection_angle _).fun_sub (PlanarSupport.continuous_projection_angle _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem averaged_pair_nonneg (j : Pair node indexOf indexNode) : 0 ≤ j.lossWeight pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.directional_loss_nonneg j θ) zero_le_two

def activePair {b : B} {θ : ℝ} {i : C} (hi : indexOf (k b θ) = some i) : Pair node indexOf indexNode :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem active_pair_loss {b : B} {θ : ℝ} {i : C} (hi : indexOf (k b θ) = some i) :
    (h.activePair hi).directionalLoss pos k x θ = directionalProjection θ (pos (k b θ)) - directionalProjection θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.activePair hi).selectionAngles k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem loss_eq_zero_of_ne_active {b : B} {θ : ℝ} {j : Pair node indexOf indexNode} (hb : node j.selectedPoint = b)
    (hj : ∀ hi : indexOf (k b θ) = some j.classIndex, j ≠ h.activePair hi) : j.directionalLoss pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.selectedPoint := hb ▸ hθ.1
  exact hj (hk ▸ j.selected_class_eq) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node indexOf indexNode)]

private theorem sum_loss_eq_support_sub [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node indexOf indexNode with j.classIndex = i, j.directionalLoss pos k x θ =
      supportFunction (pos '' {a | node a = indexNode i}) θ - supportFunction (pos '' outsideClass node indexOf indexNode i) θ := by
  rw [(h.top _).support_eq_projection (Set.toFinite _), (h.out _).support_eq_projection (Set.toFinite _)]
  by_cases hi : indexOf (k (indexNode i) θ) = some i
  · have hcap : (h.activePair hi).classIndex = i := rfl
    rw [sum_eq_single_of_mem (h.activePair hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.active_pair_loss]
    intro j hj hNonzero
    obtain rfl := (mem_filter.1 hj).2
    exact h.loss_eq_zero_of_ne_active (h.selected_node_eq j) fun _ => hNonzero
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.loss_eq_zero_of_ne_active (h.selected_node_eq j) fun hi' => absurd hi' hi

theorem sum_weights_eq_integral_sub [DecidableEq C] (i : C) :
    ∑ j : Pair node indexOf indexNode with j.classIndex = i, j.lossWeight pos k x =
    halfSupportIntegral2 (pos '' {a | node a = indexNode i}) - halfSupportIntegral2 (pos '' outsideClass node indexOf indexNode i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (supportFunction (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous_supportFun ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.lossWeight, halfSupportIntegral2]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.directional_loss_integrable j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.sum_loss_eq_support_sub]

abbrev interpolatedPoints (pos : A → EuclideanPlane) (t : Pair node indexOf indexNode → ℝ) (b : B) : Set EuclideanPlane :=
  pos '' {a | node a = b ∧ indexOf a = none} ∪
    (fun j => AffineMap.lineMap (pos j.selectedPoint) (pos j.outsidePoint) (t j)) '' {j : Pair node indexOf indexNode | node j.selectedPoint = b}

private theorem support_sub_loss_le_moved_support [DecidableEq B] (t : Pair node indexOf indexNode → ℝ) (b : B) (θ : ℝ) :
    supportFunction (pos '' {a | node a = b}) θ - ∑ j with node (Pair.selectedPoint j) = b, t j * Pair.directionalLoss pos j k x θ ≤
      supportFunction (interpolatedPoints pos t b) θ := by
  have hNodeSetBounded : IsBounded (interpolatedPoints pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).support_eq_projection (Set.toFinite _)]
  rcases hi : indexOf (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact PlanarSupport.projection_le_support hNodeSetBounded (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.loss_eq_zero_of_ne_active (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.activePair hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.active_pair_loss]
    · refine le_trans (le_of_eq ?_) (PlanarSupport.projection_le_support hNodeSetBounded (Or.inr ⟨h.activePair hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PlanarSupport.directional_projection_add, PlanarSupport.directional_projection_smul, PlanarSupport.directional_projection_sub]
      change _ = _ * (directionalProjection θ (pos (x i θ)) - directionalProjection θ (pos (k b θ))) + directionalProjection θ (pos (k b θ))
      ring
    · intro j hj hNonzero
      rw [h.loss_eq_zero_of_ne_active (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.classIndex := Option.some.inj (hi.symm.trans hi')
      exact hNonzero

theorem ratio_scalar_descends [DecidableEq B] (t : Pair node indexOf indexNode → ℝ) (b : B) :
    halfSupportIntegral2 (pos '' {a | node a = b}) - ∑ j with node (Pair.selectedPoint j) = b, t j * Pair.lossWeight pos j k x ≤
      halfSupportIntegral2 (interpolatedPoints pos t b) := by
  have hNodeImageIntegrable : IntervalIntegrable (supportFunction (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous_supportFun (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (supportFunction (interpolatedPoints pos t b)) volume 0 (2 * Real.pi) :=
    (continuous_supportFun (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.selectedPoint j) = b,
      IntervalIntegrable (fun θ => t j * Pair.directionalLoss pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.directional_loss_integrable j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hNodeImageIntegrable.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.support_sub_loss_le_moved_support t b θ
  rw [intervalIntegral.integral_sub hNodeImageIntegrable hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.lossWeight, halfSupportIntegral2, ← mul_div_assoc, ← sum_div]
  linarith

end SupportSelectors

end AuxiliaryTheory.PlanarValuation.PlanarSupport2
