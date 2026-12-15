/- Reading edition
Defines measurable support selectors that maximize directional projections over finite
planar sets, and pairs of selected and outside points with directional losses. Bounds the
half-support integral after moving points along segments.
-/

module

public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2
import P.Auxiliary.S.SupportFunctionAngularIntegrals

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SeparatedPoints
variable {A B C : Type}

structure IsSupportSelector (pos : A → EuclideanPlane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, directionalProjection θ (pos a) ≤ directionalProjection θ (pos (s θ))
  measurable_fiber : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_support_selector (pos : A → EuclideanPlane) {T : Set A} (hT : T.Finite) (hNonzero : T.Nonempty) :
    ∃ s, IsSupportSelector pos T s := by
  classical
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, IsSupportSelector pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, directionalProjection θ (pos b) ≤ directionalProjection θ (pos a)} with hPDef
    have hP : MeasurableSet P := by
      simp only [hPDef, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (SupportFunction.continuous_projection_angle _)
        (SupportFunction.continuous_projection_angle _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [hPDef, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.measurable_fiber c))
  simpa using key hT.toFinset (by simpa using hNonzero)

theorem IsSupportSelector.support_eq_projection {pos : A → EuclideanPlane} {T : Set A} {s : ℝ → A} (h : IsSupportSelector pos T s)
    (hT : T.Finite) (θ : ℝ) :
    supportFunction (pos '' T) θ = directionalProjection θ (pos (s θ)) :=
  le_antisymm (SupportFunction.support_le_of_projection_le ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (SupportFunction.projection_le_support (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

variable (node : A → B) (pos : A → EuclideanPlane) (indexOf : A → Option C) (nodeOfIndex : C → B)

def outsideClass (i : C) : Set A := {a | node a = nodeOfIndex i ∧ indexOf a ≠ some i}

def Pair : Type := {j : C × A × A // indexOf j.2.1 = some j.1 ∧ j.2.2 ∈ outsideClass node indexOf nodeOfIndex j.1}

variable {node indexOf nodeOfIndex}

namespace Pair
variable (j : Pair node indexOf nodeOfIndex)

def classIndex : C := j.1.1
def selectedPoint : A := j.1.2.1
def outsidePoint : A := j.1.2.2

theorem selected_class_eq : indexOf j.selectedPoint = some j.classIndex := j.2.1
theorem outside_mem : j.outsidePoint ∈ outsideClass node indexOf nodeOfIndex j.classIndex := j.2.2

theorem finite_pairs [Finite A] [Finite C] : Finite (Pair node indexOf nodeOfIndex) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def selectionAngles : Set ℝ := {θ | k (node j.selectedPoint) θ = j.selectedPoint ∧ x j.classIndex θ = j.outsidePoint}

def directionalLoss : ℝ → ℝ := (j.selectionAngles k x).indicator fun θ => directionalProjection θ (pos j.selectedPoint) - directionalProjection θ (pos j.outsidePoint)

def lossWeight : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.directionalLoss pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure SupportSelectors (node : A → B) (pos : A → EuclideanPlane) (indexOf : A → Option C) (nodeOfIndex : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  hNodeOfIndex : ∀ a i, indexOf a = some i → node a = nodeOfIndex i
  top : ∀ b, IsSupportSelector pos {a | node a = b} (k b)
  out : ∀ i, IsSupportSelector pos (outsideClass node indexOf nodeOfIndex i) (x i)

namespace SupportSelectors
variable (h : SupportSelectors node pos indexOf nodeOfIndex k x)
include h

theorem selected_node_eq (j : Pair node indexOf nodeOfIndex) : node j.selectedPoint = nodeOfIndex j.classIndex :=
  h.hNodeOfIndex _ _ j.selected_class_eq

theorem directional_loss_integrable (j : Pair node indexOf nodeOfIndex) :
    IntervalIntegrable (j.directionalLoss pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((SupportFunction.continuous_projection_angle _).sub (SupportFunction.continuous_projection_angle _)
      ).intervalIntegrable _ _).indicator (((h.top _).measurable_fiber _).inter ((h.out _).measurable_fiber _))

theorem averaged_pair_nonneg (j : Pair node indexOf nodeOfIndex) : 0 ≤ j.lossWeight pos k x := by
  unfold Pair.lossWeight Pair.directionalLoss
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.outsidePoint (j.outside_mem.1.trans (h.selected_node_eq j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def activePair {b : B} {θ : ℝ} {i : C} (hi : indexOf (k b θ) = some i) : Pair node indexOf nodeOfIndex :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem active_pair_loss {b : B} {θ : ℝ} {i : C} (hi : indexOf (k b θ) = some i) :
    (h.activePair hi).directionalLoss pos k x θ = directionalProjection θ (pos (k b θ)) - directionalProjection θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.directionalLoss
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem loss_eq_zero_of_ne_active {b : B} {θ : ℝ} {j : Pair node indexOf nodeOfIndex} (hb : node j.selectedPoint = b)
    (hj : ∀ hi : indexOf (k b θ) = some j.classIndex, j ≠ h.activePair hi) : j.directionalLoss pos k x θ = 0 := by
  unfold Pair.directionalLoss
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.selected_class_eq) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node indexOf nodeOfIndex)]

private theorem sum_loss_eq_support_sub [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node indexOf nodeOfIndex with j.classIndex = i, j.directionalLoss pos k x θ =
      supportFunction (pos '' {a | node a = nodeOfIndex i}) θ - supportFunction (pos '' outsideClass node indexOf nodeOfIndex i) θ := by
  rw [(h.top (nodeOfIndex i)).support_eq_projection (Set.toFinite _), (h.out i).support_eq_projection (Set.toFinite _)]
  by_cases hi : indexOf (k (nodeOfIndex i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node indexOf nodeOfIndex => j.classIndex = i)
      (h.activePair hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj hNonzero => ?_]
    · exact h.active_pair_loss hi
    · have hc : j.classIndex = i := (Finset.mem_filter.1 hj).2
      exact h.loss_eq_zero_of_ne_active (hc ▸ h.selected_node_eq j) fun hi' e =>
        hNonzero (e.trans (Subtype.ext (by simp [activePair, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.classIndex = i := (Finset.mem_filter.1 hj).2
      exact h.loss_eq_zero_of_ne_active (hc ▸ h.selected_node_eq j) fun hi' => absurd (hc ▸ hi') hi

theorem sum_weights_eq_integral_sub [DecidableEq C] (i : C) :
    ∑ j : Pair node indexOf nodeOfIndex with j.classIndex = i, j.lossWeight pos k x =
    halfSupportIntegral2 (pos '' {a | node a = nodeOfIndex i}) - halfSupportIntegral2 (pos '' outsideClass node indexOf nodeOfIndex i) := by
  have hI : ∀ K : Set EuclideanPlane, IsBounded K → IntervalIntegrable (supportFunction K) volume 0 (2 * Real.pi) :=
    fun K hK => (continuous_supportFun hK).intervalIntegrable _ _
  unfold Pair.lossWeight halfSupportIntegral2
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.directional_loss_integrable j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.sum_loss_eq_support_sub i θ)

abbrev interpolatedPoints (pos : A → EuclideanPlane) (t : Pair node indexOf nodeOfIndex → ℝ) (b : B) : Set EuclideanPlane :=
  pos '' {a | node a = b ∧ indexOf a = none} ∪
    (fun j => AffineMap.lineMap (pos j.selectedPoint) (pos j.outsidePoint) (t j)) ''
      {j : Pair node indexOf nodeOfIndex | node j.selectedPoint = b}

omit h in
private theorem interpolated_points_bounded (t : Pair node indexOf nodeOfIndex → ℝ) (b : B) :
    IsBounded (interpolatedPoints pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem support_sub_loss_le_moved_support [DecidableEq B] (t : Pair node indexOf nodeOfIndex → ℝ) (b : B) (θ : ℝ) :
    supportFunction (pos '' {a | node a = b}) θ - ∑ j with node (Pair.selectedPoint j) = b, t j * Pair.directionalLoss pos j k x θ ≤
      supportFunction (interpolatedPoints pos t b) θ := by
  rw [(h.top b).support_eq_projection (Set.toFinite _)]
  have hNodeEq : node (k b θ) = b := (h.top b).mem θ
  rcases hc : indexOf (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact SupportFunction.projection_le_support (interpolated_points_bounded t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨hNodeEq, hc⟩, rfl⟩) θ
    · rw [h.loss_eq_zero_of_ne_active (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node indexOf nodeOfIndex => node j.selectedPoint = b) (h.activePair hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hNodeEq⟩) fun j hj hNonzero => ?_]
    · have hy := SupportFunction.projection_le_support (interpolated_points_bounded (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.activePair hc, hNodeEq, rfl⟩) θ
      rw [h.active_pair_loss hc]
      simp only [Pair.selectedPoint, Pair.outsidePoint, activePair, AffineMap.lineMap_apply_module,
        SupportFunction.directional_projection_add, SupportFunction.directional_projection_smul] at hy ⊢
      linarith
    · rw [h.loss_eq_zero_of_ne_active (Finset.mem_filter.1 hj).2 fun hi' e => hNonzero (e.trans
        (Subtype.ext (by simp [activePair, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem ratio_scalar_descends [DecidableEq B] (t : Pair node indexOf nodeOfIndex → ℝ) (b : B) :
    halfSupportIntegral2 (pos '' {a | node a = b}) - ∑ j with node (Pair.selectedPoint j) = b, t j * Pair.lossWeight pos j k x ≤
      halfSupportIntegral2 (interpolatedPoints pos t b) := by
  set s := univ.filter fun j : Pair node indexOf nodeOfIndex => node j.selectedPoint = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.directionalLoss pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.directional_loss_integrable j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (continuous_supportFun ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((continuous_supportFun (interpolated_points_bounded t b)).intervalIntegrable _ _)
    fun θ _ => h.support_sub_loss_le_moved_support t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold halfSupportIntegral2 Pair.lossWeight
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end SupportSelectors

end AuxiliaryTheory.PlanarValuation.SeparatedPoints
