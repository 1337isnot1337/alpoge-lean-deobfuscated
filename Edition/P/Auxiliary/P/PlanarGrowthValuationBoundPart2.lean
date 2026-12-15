/- Reading edition
Bounds the combined valuation of a base tensor and a decorated branch embedding by node
entropies, logarithmic support sizes and growth constants, assuming a planar growth
function and large component entropies.
-/

module

public import P.Auxiliary.D.DecoratedGraphEvaluationsPart3
import P.Auxiliary.I.InitialLabelContractionBoundsPart2
import P.Auxiliary.C.ClusterInsertionCorrectionDecompositionPart2
import P.Auxiliary.I.IntervalModelFullExposureComparisonPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀]
  [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem graded_action_add_val_le (F : Flat) [Nonempty V] {D : PlanarGrowthData B} {ε γ₀ G Φ : ℝ} (hD : D.Good ε γ₀)
    (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → EuclideanPlane)
    (hG : Flat.halfSupportIntegral (D.extendedPositions y) ≤ G) (t : Decoration D Z W)
    (hact : t.weightedLabelSum T ≠ 0)
    (hΦ : HasLabelCostBound F.toTensorValuation (T.tensor2 T₀) y D.node D.pos Φ fun b => halfSupportIntegral2 (D.nodePoints b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.componentEntropy i) :
    F.val (mkLabeled (T₀.exposeGrades D.node) (Sum.elim y D.pos)) + F.val (mkLabeled (t.weightedLabelSum T) (D.extendedPositions y)) ≤
      Φ + ∑ b, t.nodeEntropy b + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) +
          Fintype.card D.C * (G * Real.log 2) := by
  classical
  have key : ∀ H s, TensorGrowth.growthTensor t T T₀ s H ≠ 0 →
      F.val (mkLabeled (TensorGrowth.growthTensor t T T₀ s H) (D.extendedPositions y)) ≤
        Φ + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.nodeEntropy b +
          (∑ i ∈ H, halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i})) * Real.log (Fintype.card Z₀) +
            H.card * (G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => intro s h; simpa using TensorGrowth.val_initial_tensor_le t T T₀ s hD F y hΦ h
    | @insert i H hi ih =>
      intro s h
      haveI : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.nodeOfIndex i)⟩
      have := TensorGrowth.val_insert_component_le t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi, card_insert_of_notMem hi]
      push_cast
      linarith
  obtain ⟨hN, hAction⟩ := TensorGrowth.exposeGrades_add_action_le_full t T T₀ hD F y h0 hact
  have hk := key univ _ hN
  rw [card_univ] at hk
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end AuxiliaryTheory.PlanarValuation
