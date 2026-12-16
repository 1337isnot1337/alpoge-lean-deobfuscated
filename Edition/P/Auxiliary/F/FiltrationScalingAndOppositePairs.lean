/- Reading edition
Equips Filtration2 L as a CompleteCATZeroSpace and MetricCone via scaling, and defines
opposite pairs x ⊞₂ x' = 0 and families with canceling step-indicator pairings.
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
theorem filtration_completeCATZeroSpace : CompleteCATZeroSpace (Filtration2 L) := FiltrationCalculus.filtration_completeCATZeroSpace
instance : CompleteCATZeroSpace (Filtration2 L) := filtration_completeCATZeroSpace
theorem scale_one (x : Filtration2 L) : scaleFiltration 1 x = x := by ext a; simp [step_scale]
theorem scale_mul (s t : ℝ≥0) (x : Filtration2 L) : scaleFiltration (s * t) x = scaleFiltration s (scaleFiltration t x) := FiltrationCalculus.scale_mul s t x
theorem scale_zero (x : Filtration2 L) : scaleFiltration 0 x = const 0 := by ext a; simp [step_scale]
theorem dist_scale_scale (t : ℝ≥0) (x y : Filtration2 L) : dist (scaleFiltration t x) (scaleFiltration t y) = t * dist x y := FiltrationCalculus.dist_scale_scale t x y
theorem dist_scale_same_point (s t : ℝ≥0) (x : Filtration2 L) :
    dist (scaleFiltration s x) (scaleFiltration t x) = |(s:ℝ) - t| * dist x (const 0) := FiltrationCalculus.dist_scale_same_point s t x
instance : MetricCone (Filtration2 L) where
  zero := const 0
  smul := scaleFiltration
  one_smul := scale_one
  mul_smul := scale_mul
  zero_smul' := scale_zero
  dist_smul_smul2 := dist_scale_scale
  dist_scale := dist_scale_same_point
theorem zero_eq_const : (0 : Filtration2 L) = const 0 := rfl
theorem smul_eq_scaleFiltration (t : ℝ≥0) (x : Filtration2 L) : t • x = scaleFiltration t x := rfl
theorem zero_step (a : ℝ) : (0 : Filtration2 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem smul_step_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open MetricCone
def IsOpposite (x x' : Filtration2 L) : Prop := x ⊞₂ x' = 0
def IsCellSplit (x x' : Filtration2 L) (S : L) : Prop := pairing2 (indicator2 S) x + pairing2 (indicator2 S) x' = 0
def CancelsOnSteps (x x' z : Filtration2 L) : Prop := ∀ a, IsCellSplit x x' (z.step a)
structure CompatibleOppositePairs {J : Type} (x x' : J → Filtration2 L) : Prop where
  isOpposite : ∀ j, IsOpposite (x j) (x' j)
  cancelsOnSteps : ∀ i j, CancelsOnSteps (x i) (x' i) (x j) ∧ CancelsOnSteps (x i) (x' i) (x' j)
end Filtration2

end AuxiliaryTheory
