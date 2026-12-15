import RationalAbc.LocalEstimate.PrimitiveFrame

/-!
# Three frame tests

Project 11, P.M30832:34–40. A diagonal submodule is given by a finite
list of allowable levels, optionally followed by the entire tail. The
coordinate test separates finitely generated submodules that avoid a
coordinate from those containing a tail and the chosen vector. The last
submodule uses the twisted first vector and p times the second.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
variable {p m : ℕ}

def DiagonalIn (g : BlockFrame p m) (N : BlockSubmodule p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = framePrefix g j ∨ N = framePrefix g j ⊔ frameTail g d)

def AvoidsOrContains (g : BlockFrame p m) (l : ℕ) (N : BlockSubmodule p m) : Prop := (N.FG ∧ N ≤ frameHyperplane g l) ∨ (ContainsTail N ∧ frameVector g l ∈ N)

def twistedPlane (g : BlockFrame p m) (s : ZMod (p ^ (m + 1))) : BlockSubmodule p m :=
  Submodule.span _ {frameVector g 0 + s • frameVector g 1, (p : ZMod (p ^ (m + 1))) • frameVector g 1}

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
