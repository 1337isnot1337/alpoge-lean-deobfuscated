/- Reading edition
Constructs a growth action compatibility structure from orthogonality and graded
hypotheses, by extracting a suitable transversal and fixed data from the even-embedded
family.
-/

module

public import P.AuxiliaryBounds.O.OppositePairGramIdentitiesForGrowth
public import P.AuxiliaryBounds.S.ScaledShiftFamilyNormBounds
import P.AuxiliaryBounds.F.FiltrationProfileTagsAndPrefixSupport

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_equivariant_asymptotic_limit)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}
theorem nonempty_growth_lift_data (h : WindowBounds p η l) (hG : Good D η l j G) : Nonempty (GrowthLiftData D η l G) := by
  obtain ⟨T⟩ := exists_equivariant_asymptotic_limit (D.B evenEmbedding).lattice_unitDim_eq _ _ fun g => (eventually_fixed_and_eq_growth_sum h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (InvariantAction.filtrationProfile_tagFamily T h hG).exists_realization3 T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
