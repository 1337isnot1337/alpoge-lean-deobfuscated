/- Reading edition
Establishes existence of growth action compatibility data from the orthogonality
hypothesis and the defining properties of a growth function.
-/

module

public import P.PrimeCoordinates.O.OppositePairCancellationEstimatesPart2
public import P.PrimeCoordinates.G.GrowthCompatibleScaledShiftFamiliesPart2
import P.PrimeCoordinates.T.TagProfileInvarianceAndImportsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}
theorem nonempty_growth_action_compatibility (h : WindowParameterBounds p η l) (hG : Good D η l j G) : Nonempty (GrowthActionCompatibility D η l G) := by
  obtain ⟨T⟩ := exists_equivariant_asymptotic_limit (D.B evenEmbedding).lattice_unitDim_eq _ _ fun g => (eventually_fixed_and_eq_generatorSum h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (InvariantAction.lifted_filtration_profile T h hG).exists_realization3 T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end AuxiliaryTheory.PrimeCoordinates
