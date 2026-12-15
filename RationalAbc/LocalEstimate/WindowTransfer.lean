import RationalAbc.LocalEstimate.FlagRealization
import RationalAbc.LocalEstimate.ReferenceTransfer
import RationalAbc.LocalEstimate.WindowEnergy
import RationalAbc.LocalEstimate.WindowLimit

/-!
# From the finite window inequality to transfer

At node 1 the loss after rounding grows at most linearly along
powers of p. Pass to the limits of WindowLimit to remove the energy
and boundary errors for the sampled flag. This constructs
the action at every precision required in ReferenceTransfer.

The finite bound for the sampled reference triple remains an input, as
do the exact integral and limiting formulas for interpolation.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M81604 · lines 22–27
def referenceTriple (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → D v ⊞₂ D w = 0)
    (zero : ∀ a, (D (0 : ZMod p)).distribution {a} = 0)
    (j : ℕ) (G : IntegerResolution M)
    (cuts : ∀ i : ℤ, G.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j) ∧
      G.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))) : SampledTriple M :=
  let pair : IsOpposite (D (0 : ZMod p)) (D OnePoint.infty) := opp _ _ (by simp)
  ⟨D (0 : ZMod p), D OnePoint.infty, D (1 : ZMod p), G, 1 / p ^ j,
    fun a => pair.isCompl_of_no_atom (zero a), fun i => by rw [(cuts i).1, mul_one_div],
    fun i => by rw [(cuts i).2, mul_one_div]⟩

-- Project 11 · P.M81604 · lines 18–29, P.M93192 · lines 58–63,
-- followed by the transfer argument at P.M35418 lines 29–36.
theorem transfer_of_window_bound [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
    [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    {W : M.Sub Unit → Type} [∀ O, MetricSpace (W O)] [∀ O, MetricCone (W O)]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (Q : ∀ O : M.Sub Unit, ProjectiveInterpolation K
      (LatticeFiltration ((M.subquotient O ⊤ le_top).Sub Unit)) (W O))
    (limits : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p))
    (down : ∀ O, (Q O).HasJetLimits (M := M.subquotient O ⊤ le_top) ⊥ id p (inverseFrobenius K p))
    (four : J.FourPointProbe) (four' : ∀ O, (Q O).FourPointProbe)
    (integral : ∀ O, (Q O).IntegralJetSteps)
    (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → D v ⊞₂ D w = 0)
    (fixed : J.ThreeNodeFixed (primeNodes K p) D)
    (zero : ∀ a, (D (0 : ZMod p)).distribution {a} = 0)
    (one : ∀ a, (D (1 : ZMod p)).distribution {a} = 0)
    (integralBase : J.IntegralJetSteps)
    (finite : ∀ (j : ℕ) (G : IntegerResolution M)
      (cuts : ∀ i : ℤ, G.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j) ∧
        G.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))),
      (referenceTriple D opp zero j G cuts).FiniteWindowBound p (windowEnergy J (primeNodes K p) D)) :
    J.TransferLaw (primeNodes K p) (fun v => D (invFun (primeNodes K p) v)) (tripleBackground D) := by
  refine transfer_of_third_flags Q limits down four four' integral D opp fixed zero one
    (sampled_third_flag D opp one ?_)
  intro j G cuts n β
  have scale := limits.primeScale integralBase four (primeNodes K p) (inverseFrobenius_fixed K p)
  have linear := linear_windowEnergy J (primeNodes K p) D four scale fixed
  let S := referenceTriple D opp zero j G cuts
  rw [← mul_one_div]
  exact S.binomial_shift p _ (finite j G cuts) linear (j := j) rfl zero n β

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
