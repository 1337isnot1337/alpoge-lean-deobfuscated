/- Reading edition
Defines schemes of level functions satisfying compatibility, approximation, and moment
conditions and constructs a scheme from each weighted support system when p ≥ 7.
-/

module
public import P.CoordinateModels.L.LogarithmicWindowApproximation
public import P.PrimeCoordinates.C.CoordinateTailsAndTaggedSlotsPart2
import P.CoordinateModels.L.LimitsOfGradedApproximationSequencesPart2

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

structure Scheme2 (D : WeightedSupportSystem W) where
  Z : (ℝ → ℝ≥0) → ∀ j, LevelFunction W j
  hScaledBound8 : 7 ≤ p
  zero : ∀ γ E, isWindowWeight p γ → Uniform2 E → Z γ 0 E = 0
  symmetric2 : ∀ γ j, isWindowWeight p γ → EquivariantPolarFamily (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, isWindowWeight p γ → Uniform2 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), isWindowWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  controlled_approx_of_same_point : ∀ γ j E, isWindowWeight p γ → Uniform2 E → ControlledApprox (prefixPartitionSum W j E) (Z γ j E) (weighted_digit_sum_mem D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, isWindowWeight p γ → isWindowWeight p γ' → j ≤ n → j' ≤ n → Uniform2 E →
    pairing2 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * logInner p γ γ'
  mass : ∀ γ j E, isWindowWeight p γ → Uniform2 E → pairing2 (partitionValue W E) (Z γ j E) = j * logIntegral p γ
  link : ∀ η l, PrimeCoordinates.WindowParameterBounds p η l → joinShiftedUnit η l ⊆ admissibleWindow p → ∀ (L : OrderedLevels D η l) j E, Uniform2 E →
    Z (windowIndicator η l) j E = L.G j E

abbrev Scheme2.G {D : WeightedSupportSystem W} (S : Scheme2 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : LevelFunction W n := (S.Z γ j).up n

variable [W.IsDense] {D : WeightedSupportSystem W}

theorem scheme_nonempty (D : WeightedSupportSystem W) (hp : 7 ≤ p) : Nonempty (Scheme2 D) := by
  classical
  let A : ∀ γ, isWindowWeight p γ → WindowConstruction.GradedApproximationSequence D γ := fun γ h => (WindowConstruction.nonempty_graded_approximation D hp h).some
  exact ⟨{
    Z := fun γ j => if h : isWindowWeight p γ then (A γ h).Z j else fun _ => 0
    hScaledBound8 := hp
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
      simp only [isWindowWeight_windowIndicator hI, ↓reduceDIte]
      exact (A _ (isWindowWeight_windowIndicator hI)).limit_eq_of_graded_family (WindowConstruction.graded_family_window_indicator hP hI L) hE }⟩

end AuxiliaryTheory.CoordinateModels
