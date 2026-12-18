/- Reading edition
Packages level functions for window weights with symmetry, approximation, pairing, and
compatibility conditions, and constructs such a scheme for primes at least seven.
-/

module
public import P.AuxiliaryBounds.W.WindowWeightsLogMeasure
public import P.AuxiliaryBounds.C.CoordinateTailsAndTaggedSlots
import P.AuxiliaryBounds.L.LimitsOfGradedWeightApproximations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

structure Scheme2 (D : WeightedSupportData W) where
  Z : (ℝ → ℝ≥0) → ∀ j, DigitFamily W j
  hSevenLeP4 : 7 ≤ p
  zero : ∀ γ E, SupportedWeight p γ → Uniform2 E → Z γ 0 E = 0
  symmetric2 : ∀ γ j, SupportedWeight p γ → EquivariantPolarFamily (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, SupportedWeight p γ → Uniform2 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), SupportedWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    ExpansionData2.IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  controlled_approx_of_same_point : ∀ γ j E, SupportedWeight p γ → Uniform2 E → ControlledApprox (prefixPartitionSum W j E) (Z γ j E) (digitWeightedSum D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, SupportedWeight p γ → SupportedWeight p γ' → j ≤ n → j' ≤ n → Uniform2 E →
    pairing2 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * weightInner p γ γ'
  mass : ∀ γ j E, SupportedWeight p γ → Uniform2 E → pairing2 (partitionValue W E) (Z γ j E) = j * weightMass p γ
  link : ∀ η l, PrimeCoordinates.WindowBounds p η l → joinShiftedUnit η l ⊆ admissibleInterval p → ∀ (L : OrderedLevels D η l) j E, Uniform2 E →
    Z (windowWeight η l) j E = L.G j E

abbrev Scheme2.G {D : WeightedSupportData W} (S : Scheme2 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : DigitFamily W n := (S.Z γ j).up n

variable [W.IsDense] {D : WeightedSupportData W}

theorem nonempty_of_seven_le (D : WeightedSupportData W) (hp : 7 ≤ p) : Nonempty (Scheme2 D) := by
  classical
  let A : ∀ γ, SupportedWeight p γ → WindowConstruction.GradedFamilyApproximation D γ := fun γ h => (WindowConstruction.nonempty_graded_family_approximation D hp h).some
  exact ⟨{
    Z := fun γ j => if h : SupportedWeight p γ then (A γ h).Z j else fun _ => 0
    hSevenLeP4 := hp
    zero := fun γ E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).topPath hE
    symmetric2 := fun γ j h => by simp only [h, ↓reduceDIte]; exact (A γ h).symmetric2 j
    unit := fun γ j β E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).scaleParameter β hE
    sh := fun γ n j j' i h hj hj' hi => by
      simp only [h, ↓reduceDIte]; exact (A γ h).shift2 i hj hj' hi
    controlled_approx_of_same_point := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).controlled_approx_of_same_point hE
    gram := fun γ γ' n j j' E h h' hj hj' hE => by
      simp only [h, h', ↓reduceDIte]; exact (A γ h).blockMinGram (A γ' h') hj hj' hE
    mass := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).mass2 hE
    link := fun η l hP hI L j E hE => by
      simp only [supportedWeight_window hI, ↓reduceDIte]
      exact (A _ (supportedWeight_window hI)).limit_eq_of_graded_family (WindowConstruction.graded_family_window_indicator hP hI L) hE }⟩

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
