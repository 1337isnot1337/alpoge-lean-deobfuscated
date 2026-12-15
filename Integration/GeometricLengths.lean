import Integration.RawRules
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

The final reduction takes the raw rule estimate for these lengths.
UniformSelection supplies it from the archived rule and the lifts.
The geometric comparison and the grid extensions still depend on
project 11. The standalone replay covers both abstract transfers.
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
theorem geometric_length_estimate_of (estimate : w873140.w779380 w873140.w885786) :
    LocalLengthEstimate geometricLengths := by
  apply WordLengthModel.read_estimate
  intro ι _ _ dep n c E hι hdep hc hE
  obtain ⟨s, hA, hε, hN, hFN, bounds⟩ := estimate dep n c E hι hdep hc hE
  refine ⟨s, hA, hε, hN, hFN, ?_⟩
  intro p _ _ σ u V y k hk hσ hp
  exact bounds p u.W u.ζ σ u.X y k hk u.realization u.independent hσ hp

theorem geometric_length_estimate : LocalLengthEstimate geometricLengths :=
  geometric_length_estimate_of @local_estimate

-- Project 11 · P.M67108 · lines 69–76 and 86–87 · adapted
-- The original estimate chooses the space, its realization and X
-- before y'. Bundle these data once and keep the same length on each
-- side of every inequality.
theorem geometric_rule_estimate {L : ℕ → ℕ → ℕ} (h : w873140.w904974 L) :
    RawRuleEstimate geometricLengths L := by
  apply WordLengthModel.read_ruleEstimate
  intro T t s m J hsize ht hJ M hM hMJ
  obtain ⟨q, hq, hqM, hqJ, choose⟩ := h T t s m J hsize ht hJ M hM hMJ
  refine ⟨q, hq, hqM, hqJ, ?_⟩
  intro y e hy
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hpM, hr, hi, hm, hσ, rules⟩ := choose y e hy
  exact ⟨p, hp, hp0, σ, ⟨W, ζ, X, hr, hi⟩, hpM, hm, hσ, rules⟩

-- Project 11 · P.M12451 · lines 25–28 · adapted
-- Use the recursive extension from P.M81580, line 111, and the
-- factorial extension assembled together with elimination.
theorem uniform_selection_of_geometric_estimates {L : ℕ → ℕ → ℕ}
    (estimate : LocalLengthEstimate geometricLengths)
    (rules : RawRuleEstimate geometricLengths L) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope L) :=
  uniform_prime_selection_of_rules geometricLengths estimate rules
    w403962.v823908.w607789 Elimination.extend_from_bounded_grid pointwise_transfer_holds

theorem uniform_selection_of_geometric_rules {L : ℕ → ℕ → ℕ}
    (rules : RawRuleEstimate geometricLengths L) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope L) :=
  uniform_selection_of_geometric_estimates geometric_length_estimate rules

-- Project 11 · P.M51623 · lines 25–30 · adapted
theorem abc_and_logGap_of_geometric_rules
    (rules : RawRuleEstimate geometricLengths explicitGrowth) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection Elimination.eliminate
    (uniform_selection_of_geometric_rules rules)

end RationalAbcReading.Original
