import RationalAbc.RankCuts
import RationalAbc.PotentialEncoding

/-!
# Assembling the integer frame

The endpoint variables and their box law are fixed before any primes
are chosen. Select q and its common increment m, turn them into caps,
then interpret integer expressions by a single global valuation.
The coordinate experiment supplies both the sample and locality.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open ResidueSampling

variable {A : ArithmeticData} {G : ResidueGeometry A}

namespace IntegerGrid
variable {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {b C Q m : ℕ}
  {q : Nat.Primes} (R : IntegerGrid T S J t Q)

-- Project 11 · P.M61457 · lines 82–96
-- Project 11 · P.M97351 · lines 170–183, 246–247
-- Only the first prime is fixed. All directions share the same rank
-- function and the same sample of endpoint variables.
def toFrame (D : RankReduction G) (pre : Preconditions S b C J t Q)
    (bounds : FrameBounds T Q) (hm : PrimeStep S J t Q q m)
    (f : IntegerAtom T → D.carrier) : IntegerFrame (T := T) S J where
  q := q
  mem := hm.mem
  cap l := m * gridHeight Q (T.τ l)
  lower l := (hm.cap_bounds pre (bounds.weights l)).1
  Z := R.sample
  value x := D.rank (x.eval f)

end IntegerGrid

-- Project 11 · P.M17789 · lines 26–78
-- Project 11 · P.M70656 · lines 175–189
-- Project 11 · P.M98938 · lines 71–239
-- Preparation is independent of the forbidden integer and the list
-- of directions. Given all the edge transfers for q,m, realize the
-- global atoms once. The arithmetic potential laws then apply to
-- each supported list of directions before choosing representatives.
def GridSupply {D : RankReduction G} (H : CutGeometry D) (h : fromArithmetic A = Coordinates.experiment) : Prop :=
  ∀ {T : RuleSystem} {S : SizeWitness A T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q),
    ∃ R : IntegerGrid T S J t Q,
      BoxTuple h R.sample (gridSize (T := T) J t Q ∘ endpoint T Q) ∧
      ∀ (q : Nat.Primes) (m : ℕ) (hm : PrimeStep S J t Q q m),
        (∀ x : GridEdge T Q, (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) → R.step x q m) →
        ∃ f : IntegerAtom T → D.carrier,
          (R.toFrame D pre bounds hm f).LiftedAtoms H Q f ∧
          ∀ directions : List (T.ι → ℝ≥0), (∀ ω ∈ directions, R.direction ω q) →
            Nonempty (IntegerFrame.IntegerPotential (R.toFrame D pre bounds hm f) D Q f directions)

-- Project 11 · P.M61457 · lines 76–98
-- Project 11 · P.M39455 · lines 52–73
theorem integer_supply_of_grid {D : RankReduction G} {H : CutGeometry D}
    {h : fromArithmetic A = Coordinates.experiment} (supply : GridSupply H h) :
    IntegerSupply G := by
  intro T S b C Q J t pre bounds directions M hd hM hsize
  obtain ⟨R, box, realize⟩ := supply pre bounds
  obtain ⟨q, m, ⟨hm, edges, dirs⟩, hqM⟩ := R.choose_prime pre bounds directions M hd hM hsize
  obtain ⟨f, atom, laws⟩ := realize q m hm edges
  obtain ⟨V⟩ := laws directions dirs
  refine ⟨R.toFrame D pre bounds hm f, hqM, ?_, (atom.atomic h pre bounds).compares pre (fun _ => rfl),
    V.encodes pre (fun _ => rfl)⟩
  exact IntegerFrame.samples_of_box pre bounds box fun α =>
    IntegerGrid.size_lower pre (endpoint T Q α)

theorem rank_selection_of_grid {D : RankReduction G} {H : CutGeometry D}
    {h : fromArithmetic A = Coordinates.experiment} (supply : GridSupply H h) :
    RankSelection A G.ranks :=
  rank_selection (localComposition_of_coordinates h) (integer_supply_of_grid supply)

-- Project 11 · P.M35315 · lines 34–41
theorem raw_rule_estimate_of_grid {D : RankReduction G} {H : CutGeometry D}
    {h : fromArithmetic A = Coordinates.experiment}
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (lift : LevelLiftEstimate A) (model : Exchange.LevelRealization A)
    (grid : GridSupply H h) : RawRuleEstimate G.model explicitGrowth :=
  raw_rule_estimate_of_levels hc supply degree_nn (Coordinates.sampling h) lift model
    (rank_selection_of_grid grid)

end Selection

end RationalAbcReading.Preliminary
