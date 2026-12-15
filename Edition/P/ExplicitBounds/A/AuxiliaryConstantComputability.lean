/- Reading edition
Defines a five argument constant from imported explicit constants and the proposition that
it is computable as a function of tuples of natural numbers.
-/

import P.ExplicitBounds.I.InfinitePlaceAuxiliaryConstruction
import P.ExplicitBounds.F.FinitePlaceGroupingAndHeightBounds
import P.ExplicitBounds.H.HouseBoundsForMaximalMinors
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
def importedKappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := importedKappa23 importedKappa25 importedKappa26 importedKappa27

def AuxiliaryConstantComputable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => importedKappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end ArithBounds.SubspaceTheorem2
