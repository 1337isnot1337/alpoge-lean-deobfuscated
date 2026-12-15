/- Reading edition
Establishes the metric scaling laws for filtrations and defines opposite pairs and
families whose inner product contributions cancel on one another’s steps.
-/

module

public import P.Auxiliary.F.FiltrationMetricCompleteness
public import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationPairingAndCATZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
theorem filtration_box_structure : CompleteCATZeroSpace (Filtration2 L) := FiltrationCalculus.filtration_box_structure
instance : CompleteCATZeroSpace (Filtration2 L) := filtration_box_structure
theorem scale_one (x : Filtration2 L) : scale_transfer_props 1 x = x := by ext a; simp [step_scale]
theorem scale_mul (s t : ℝ≥0) (x : Filtration2 L) : scale_transfer_props (s * t) x = scale_transfer_props s (scale_transfer_props t x) := FiltrationCalculus.scale_mul s t x
theorem scale_zero (x : Filtration2 L) : scale_transfer_props 0 x = const 0 := by ext a; simp [step_scale]
theorem dist_scale_scale (t : ℝ≥0) (x y : Filtration2 L) : dist (scale_transfer_props t x) (scale_transfer_props t y) = t * dist x y := FiltrationCalculus.dist_scale_scale t x y
theorem dist_scale_same_point (s t : ℝ≥0) (x : Filtration2 L) :
    dist (scale_transfer_props s x) (scale_transfer_props t x) = |(s:ℝ) - t| * dist x (const 0) := FiltrationCalculus.dist_scale_same_point s t x
instance : MetricCone (Filtration2 L) where
  zero := const 0
  smul := scale_transfer_props
  one_smul := scale_one
  mul_smul := scale_mul
  zero_smul' := scale_zero
  dist_smul_smul2 := dist_scale_scale
  dist_scale := dist_scale_same_point
theorem zero_eq_mk2 : (0 : Filtration2 L) = const 0 := rfl
theorem smul_eq_actOn (t : ℝ≥0) (x : Filtration2 L) : t • x = scale_transfer_props t x := rfl
theorem zero_step (a : ℝ) : (0 : Filtration2 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem smul_step_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open MetricCone
def IsOpposite (x x' : Filtration2 L) : Prop := x ⊞₂ x' = 0
def IsCellSplit (x x' : Filtration2 L) (S : L) : Prop := pairing2 (indicator2 S) x + pairing2 (indicator2 S) x' = 0
def CancelsOnSteps (x x' z : Filtration2 L) : Prop := ∀ a, IsCellSplit x x' (z.step a)
structure CompatibleOppositePairs {J : Type} (x x' : J → Filtration2 L) : Prop where
  of_equiv2 : ∀ j, IsOpposite (x j) (x' j)
  eval_pairing_cancels : ∀ i j, CancelsOnSteps (x i) (x' i) (x j) ∧ CancelsOnSteps (x i) (x' i) (x' j)
end Filtration2

end AuxiliaryTheory
