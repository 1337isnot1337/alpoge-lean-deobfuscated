/- Reading edition
Defines lift steps between growth functions, shows a lift step exists from any growth
function under an orthogonality hypothesis, and builds an ordered sequence of levels
starting at zero by recursion.
-/

module

public import P.PrimeCoordinates.E.EnergyLiftFromInterpolationAtSixPart2
public import P.PrimeCoordinates.G.GrowthCompatibilityLiftStepCopy

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}

def IsStepConstant (D : WeightedSupportSystem W) (η l : ℝ) {j : ℕ} (G : LevelFunction W j) (G' q : LevelFunction W (j + 1)) : Prop :=
  ∃ O : GrowthActionCompatibility D η l G, O.Lift 1 (windowIndicator η l) G' ∧ O.Lift (upperThreshold η l) (energy η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Uniform2 L →
    dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_liftStep (h : WindowParameterBounds p η l) {j : ℕ} {G : LevelFunction W j} (hG : Good D η l j G) :
    ∃ G' q, Good D η l (j + 1) G' ∧ IsStepConstant D η l G G' q := by
  obtain ⟨O⟩ := nonempty_growth_action_compatibility h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • prependDigit G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.lift_successor_one h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.exists_energy_lift_of_indicator_lift h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.exists_window_lift_approx h hG hq
  exact ⟨_, q, hG'.curve_point_gives_solution h hG, O, hG', hq, hd⟩
structure OrderedLevels (D : WeightedSupportSystem W) (η l : ℝ) where
  G : ∀ j, LevelFunction W j
  q : ∀ j, LevelFunction W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Good D η l j (G j)
  step : ∀ j, IsStepConstant D η l (G j) (G (j + 1)) (q j)

theorem exists_lp_isometry_of_opposite_pairs (h : WindowParameterBounds p η l) : Nonempty (OrderedLevels D η l) := by
  choose hxPolar q hg hs using fun j G (hG : Good D η l j G) => exists_liftStep h hG
  let T : ∀ j, {G : LevelFunction W j // Good D η l j G} := fun j =>
    Nat.rec ⟨_, zero_family_at_zero h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end AuxiliaryTheory.PrimeCoordinates
