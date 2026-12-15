/- Reading edition
Reduces integral elements to coordinate vectors modulo q via a basis, shifts such vectors
by an element, and records maximal absolute coordinates and coarse cell codes.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def coordReduce (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : ResidueVector D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def shiftByElement (b : Module.Basis D ℤ O) {q : ℕ} (x : ResidueVector D q) (t : O) : ResidueVector D q := x + coordReduce b q t

def maxCoordAbs (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def coordinateQuotient2 {q : ℕ} (Ω : ℕ) (x : ResidueVector D q) : D → ℕ := fun j => (x j).val / Ω

end ZeroEstimates.Field
