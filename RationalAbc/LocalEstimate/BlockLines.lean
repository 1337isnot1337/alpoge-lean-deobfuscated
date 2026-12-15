import RationalAbc.LocalEstimate.BlockMetric
import RationalAbc.LocalEstimate.BlockSupport

/-!
# Opposite pairs from a perturbed basis vector

Archive P.M61352:17–26. The first vector e₀ + erase₀(v) still has
zeroth coordinate one. It therefore generates a complement to the
hyperplane where that coordinate vanishes. Modularity and the zero
values at the top and bottom of the lattice turn this complement
into an opposite pair of filtrations.

Only the block assignment and its laws from P.M30832:62–70 enter
the calculation. The special case v = z e₁ supplies the family of
lines used for the one-slot approximations. All these lines have
the same negative half.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule
variable {p m : ℕ}

-- P.M28404:35–46 normalizes the coefficient of the omitted basis vector.
theorem erased_complement (v : BlockVector p m) :
    IsCompl (Submodule.span _ {basisVector 0 + v.erase 0}) (hyperplane p m 0) :=
  BlockSupport.isCompl_of_coord_one (by simp [basisVector])

namespace BlockLaws
variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {Z : BlockSubmodule p m → Ω.UnitFiltration} (X : BlockLaws m κ Z)

include X in
theorem perturbed_opposite (v : BlockVector p m) :
    LatticeFiltration.IsOpposite (Z (.span _ {basisVector 0 + v.erase 0})) (Z (hyperplane p m 0)) := by
  have c := erased_complement v
  rw [LatticeFiltration.IsOpposite, X.sum_of_disjoint (.inl (Submodule.fg_span_singleton _))
    (.inr (tail_hyperplane _ _ _)) c.disjoint, c.sup_eq_top, X.top]

def perturbedPair (v : BlockVector p m) : OppositePair Ω := ⟨_, _, X.perturbed_opposite v⟩

def twistedPair (z : ZMod (p ^ (m + 1))) : OppositePair Ω := X.perturbedPair (z • basisVector 1)

theorem twistedPair_up (z : ZMod (p ^ (m + 1))) :
    (X.twistedPair z).up = Z (levelSpan (basisVector 0 + z • basisVector 1) (m + 1)) := by
  simp [twistedPair, perturbedPair, level_full, basisVector, Finsupp.smul_single]

theorem twistedPair_down (z : ZMod (p ^ (m + 1))) :
    (X.twistedPair z).down = Z (hyperplane p m 0) := rfl

end BlockLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
