import RationalAbc.LocalEstimate.Constraints
import P.M35199

/-!
# Converting the two versions of a constraint word

Project 11 and the reading edition use separate inductive types. Convert
each atom in place and preserve the two binary operations. This gives
inverse maps and identifies the two truncated polynomial subspaces.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130
open w357961.w560388 (w689164)
open LocalEstimate

variable {ι V : Type}

-- Project 11 · P.M41727 · lines 13–16 · adapted
-- Project 11 · P.M56484 · lines 15–17 · adapted
def readConstraints :
    w689164 (w667447 ι V) → LatticeExpression (Constraint ι V)
  | .atom (.t z T θ) => .atom (.atPoint z T θ)
  | .atom (.c ω γ) => .atom (.weightCut ω γ)
  | .sup x y => .sup (readConstraints x) (readConstraints y)
  | .inf x y => .inf (readConstraints x) (readConstraints y)

def writeConstraints :
    LatticeExpression (Constraint ι V) → w689164 (w667447 ι V)
  | .atom (.atPoint z T θ) => .atom (.t z T θ)
  | .atom (.weightCut ω γ) => .atom (.c ω γ)
  | .sup x y => .sup (writeConstraints x) (writeConstraints y)
  | .inf x y => .inf (writeConstraints x) (writeConstraints y)

theorem read_writeConstraints (K : LatticeExpression (Constraint ι V)) :
    readConstraints (writeConstraints K) = K := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ LatticeExpression.sup hx hy
  | inf x y hx hy => exact congrArg₂ LatticeExpression.inf hx hy

theorem write_readConstraints (K : w689164 (w667447 ι V)) :
    writeConstraints (readConstraints K) = K := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ w689164.sup hx hy
  | inf x y hx hy => exact congrArg₂ w689164.inf hx hy

-- Project 11 · P.M35199 · lines 36–43 · adapted
-- Truncation reverses the order of the constraints. Joins give
-- intersections of subspaces and meets give sums.
theorem read_truncated [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (N : ℝ) (y : V → ι → ℤ) (K : w689164 (w667447 ι V)) :
    w949381.w465421 p dep N y K = truncatedConstraints p dep N y (readConstraints K) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy

end RationalAbcReading.Original
