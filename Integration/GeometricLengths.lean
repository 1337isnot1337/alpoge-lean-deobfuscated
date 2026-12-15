import Integration.LengthBounds
import Integration.LocalEstimate
import Integration.Elimination
import RationalAbc
import P.M81580

/-!
# The geometric witness for the local length model

The raw rule estimate and the local comparison must use the same
lengths. Bundle the space, its realization and the coordinate family
before choosing the integer representatives. The two conditions on
that family travel with the witness.

The final reduction assumes the raw rule estimate for these lengths.
It also imports the geometric comparison and two extension proofs
from project 11. The standalone replay covers the abstract transfer.
-/

noncomputable section

namespace RationalAbcReading.Original

open w357961 w439130
open w357961.w560388 (w689164 w816080)
open Preliminary UniformTransfer

-- Project 11 · P.M67108 · lines 57–59 · adapted
structure GeometricWitness {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] [NeZero p] (n : ℕ) (dep : ι → ℕ) (σ : ℝ) where
  W : w080701.w630197 p
  ζ : w075803.w745122 W n
  X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)
  realization : w560388.v307400 ζ (σ ^ 2)
  independent : w080701.w369767 (fun ω α => X α ω)

-- Project 11 · P.M67108 · lines 60–61 · adapted
-- The factor F and the change of cutoff belong to the estimate.
-- The model itself returns the unscaled relative length.
def geometricWords : WordLengthModel where
  Witness := @GeometricWitness
  length := by
    intro ι _ _ p _ _ n dep σ s u V y x x'
    exact w919496.rel (G.w634623 s u.ζ u.X σ y x) (G.w634623 s u.ζ u.X σ y x')

abbrev geometricLengths : LocalLengthModel := geometricWords.toReading

-- Project 11 · P.M02305 · lines 28–31 · adapted
theorem geometric_length_estimate : LocalLengthEstimate geometricLengths := by
  apply WordLengthModel.read_estimate
  intro ι _ _ dep n c E hι hdep hc hE
  obtain ⟨s, hA, hε, hN, hFN, bounds⟩ := local_estimate dep n c E hι hdep hc hE
  refine ⟨s, hA, hε, hN, hFN, ?_⟩
  intro p _ _ σ u V y k hk hσ hp
  exact bounds p u.W u.ζ σ u.X y k hk u.realization u.independent hσ hp

-- Project 11 · P.M12451 · lines 25–28 · adapted
-- Use the recursive extension from P.M81580, line 111, and the
-- factorial extension assembled together with elimination.
theorem uniform_selection_of_geometric_rules {L : ℕ → ℕ → ℕ}
    (rules : RawRuleEstimate geometricLengths L) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope L) :=
  uniform_prime_selection_of_rules geometricLengths geometric_length_estimate rules
    w403962.v823908.w607789 Elimination.extend_from_bounded_grid pointwise_transfer_holds

-- Project 11 · P.M51623 · lines 25–30 · adapted
theorem abc_and_logGap_of_geometric_rules
    (rules : RawRuleEstimate geometricLengths explicitGrowth) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection Elimination.eliminate
    (uniform_selection_of_geometric_rules rules)

end RationalAbcReading.Original
