/- Reading edition
Defines a window-weight scheme Z γ j for p ≥ 7 with level-0 vanishing, equivariance,
unit invariance, shift, ControlledApprox, Gram, mass and OrderedLevels-link axioms.
For dense W and p ≥ 7, proves scheme_nonempty by choosing graded approximations.
-/

module
public import P.CoordinateModels.W.WindowWeightsAndLogarithmicApproximation
public import P.PrimeCoordinates.T.TailDominanceSlotOrder
import P.CoordinateModels.L.LimitsOfGradedWeightFamilies

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

structure WindowWeightScheme (D : WeightedSupportSystem W) where
  Z : (ℝ → ℝ≥0) → ∀ j, LevelFunction W j
  seven_le_prime : 7 ≤ p
  zero : ∀ γ E, isWindowWeight p γ → Uniform2 E → Z γ 0 E = 0
  symmetric2 : ∀ γ j, isWindowWeight p γ → EquivariantPolarFamily (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, isWindowWeight p γ → Uniform2 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), isWindowWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    DigitCombination.ShearInvariant ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  controlledApprox_digitSum : ∀ γ j E, isWindowWeight p γ → Uniform2 E → ControlledApprox (prefixPartitionSum W j E) (Z γ j E) (weightedDigitConeSum D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, isWindowWeight p γ → isWindowWeight p γ' → j ≤ n → j' ≤ n → Uniform2 E →
    pairing2 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * logInner p γ γ'
  mass : ∀ γ j E, isWindowWeight p γ → Uniform2 E → pairing2 (partitionValue W E) (Z γ j E) = j * logIntegral p γ
  link : ∀ η l, PrimeCoordinates.WindowParams p η l → scaleWindow η l ⊆ admissibleWindow p → ∀ (L : OrderedLevels D η l) j E, Uniform2 E → Z (windowIndicator η l) j E = L.G j E

abbrev WindowWeightScheme.G {D : WeightedSupportSystem W} (S : WindowWeightScheme D) (γ : ℝ → ℝ≥0) (n j : ℕ) : LevelFunction W n := (S.Z γ j).up n

variable [W.IsDense] {D : WeightedSupportSystem W}

theorem scheme_nonempty (D : WeightedSupportSystem W) (hp : 7 ≤ p) : Nonempty (WindowWeightScheme D) := by
  classical
  let A := fun γ (h : isWindowWeight p γ) => (GradedWeightFamilies.nonempty_graded_approximation D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, LevelFunction W j := fun γ => if h : isWindowWeight p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : isWindowWeight p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    seven_le_prime := hp
    zero γ E h hE := eq h ▸ (A γ h).level_zero hE
    symmetric2 γ j h := eq h ▸ (A γ h).symmetric2 j
    unit γ j β E h hE := eq h ▸ (A γ h).unit_invariant β hE
    sh γ n j j' i h := eq h ▸ (A γ h).shearInvariant i
    controlledApprox_digitSum γ j E h hE := eq h ▸ (A γ h).controlledApprox_digitSum hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).blockMinGram (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).mass2 hE
    link η l h hI L j E hE := eq (isWindowWeight_windowIndicator hI) ▸ (A _ (isWindowWeight_windowIndicator hI)).limit_eq_of_graded_family (GradedWeightFamilies.graded_family_window_indicator h hI L) hE }⟩

end AuxiliaryTheory.CoordinateModels
