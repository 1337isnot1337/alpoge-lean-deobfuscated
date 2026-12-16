/- Reading edition
Defines one lift step with its quantitative distance bound, derives existence of a
successor level from the orthogonality hypothesis, and assembles an infinite ordered tower
of levels by dependent choice.
-/

module

public import P.AuxiliaryBounds.E.EnergyLiftFromIndicatorLift
public import P.AuxiliaryBounds.G.GrowthCompatibleLiftScaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {η l : ℝ}

def IsGrowthSuccessor (D : WeightedSupportData W) (η l : ℝ) {j : ℕ} (G : DigitFamily W j) (G' q : DigitFamily W (j + 1)) : Prop :=
  ∃ O : GrowthLiftData D η l G, O.Lift 1 (windowWeight η l) G' ∧ O.Lift (upperThreshold η l) (energy η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Uniform2 L →
    dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_growth_successor (h : WindowBounds p η l) {j : ℕ} {G : DigitFamily W j} (hG : Good D η l j G) :
    ∃ G' q, Good D η l (j + 1) G' ∧ IsGrowthSuccessor D η l G G' q := by
  obtain ⟨O⟩ := nonempty_growth_lift_data h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • prependDigit G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.lift_prepend_digit h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.exists_energy_lift_of_indicator_lift h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.exists_window_lift_with_meet_bound h hG hq
  exact ⟨_, q, hG'.is_growth_function h hG, O, hG', hq, hd⟩
structure OrderedLevels (D : WeightedSupportData W) (η l : ℝ) where
  G : ∀ j, DigitFamily W j
  q : ∀ j, DigitFamily W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Good D η l j (G j)
  step : ∀ j, IsGrowthSuccessor D η l (G j) (G (j + 1)) (q j)

theorem exists_lp_isometry_of_opposite_pairs (h : WindowBounds p η l) : Nonempty (OrderedLevels D η l) := by
  choose hxPolar q hg hs using fun j G (hG : Good D η l j G) => exists_growth_successor h hG
  let T : ∀ j, {G : DigitFamily W j // Good D η l j G} := fun j =>
    Nat.rec ⟨_, is_growth_function_zero h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
