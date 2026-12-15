/- Reading edition
Defines the weighted sum of lifted digits and the top residue obtained by adding two
weighted auxiliary lifts before coordinate reduction.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def lam : SampleDomain → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lift2 b (G.X k ω)

def top (j : ℕ) : SampleDomain → ResidueVector D (G.M 0) := fun ω =>
  coordReduce b (G.M 0) (lam G ω + G.totalLift * lift2 b (G.modulus5 j ω) + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω))

end ZeroEstimates.Field.DisjointSwapHelpers
