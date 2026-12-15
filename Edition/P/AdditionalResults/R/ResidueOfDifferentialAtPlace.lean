/- Reading edition
Defines the residue at a place by iteratively subtracting constant terms and dividing by
the uniformizer. Applies it to the coefficient of a differential written against the
derivation dual to x.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

def uniformizerTail (P : Place2 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (uniformizerTail P g n - algebraMap k F (P.ev (uniformizerTail P g n))) / P.u

def laurentResidue (P : Place2 k F) (g : F) : k :=
  let N : ℕ := (-P.ord2 g).toNat + 1
  P.ev (uniformizerTail P (g * P.u ^ N) (N - 1))

variable (k) in
def localBallFamily (x : F) (P : Place2 k F) (h : F) : k := laurentResidue P (h * derivWithRespectTo k P.u x)

end FunctionFields
