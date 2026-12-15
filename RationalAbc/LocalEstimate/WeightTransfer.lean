import RationalAbc.LocalEstimate.ActionQuotient
import RationalAbc.LocalEstimate.WeightTails
import RationalAbc.LocalEstimate.BoundedWeightTransfer
import RationalAbc.LocalEstimate.JetTransport

/-!
# Transfer without a bound on the weight indices

For each ε > 0 choose an admissible O of length at most ε
containing both tails. The quotient resolution has finite support.
Taking traces commutes with forming its directions, and each step
of an admissible background filtration stays admissible. Apply
bounded transfer there, then transfer_of_native_limits upstairs.
The nodes and evaluation points are images of prime-field points.
We assume matching jet-limit parameters and four-point probes for
J and every Q O. Only admissible O need the integral jet formula.
JetTransport compares the limits through the quotient trace.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M83922 · lines 75–78, P.M34042 · lines 33–47
-- and P.M35418 · lines 25–27, with the limit argument in JetTransport.
theorem weight_transfer [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    {W : M.Sub Unit → Type} [∀ O, MetricSpace (W O)] [∀ O, MetricCone (W O)]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (Q : ∀ O : M.Sub Unit, ProjectiveInterpolation K
      (LatticeFiltration ((M.subquotient O ⊤ le_top).Sub Unit)) (W O))
    (limits : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p))
    (down : ∀ O, (Q O).HasJetLimits (M := M.subquotient O ⊤ le_top) ⊥ id p (inverseFrobenius K p))
    (four : J.FourPointProbe) (four' : ∀ O, (Q O).FourPointProbe)
    (integral : ∀ O, A.Admissible O → (Q O).IntegralJetSteps) :
    J.TransferLaw (primeNodes K p) (weightDirection P ρ) {y | ∀ a, A.Admissible (y.step a)} := by
  refine transfer_of_native_limits J Q _ _ _ (Fact.out : p.Prime).one_lt limits down four four' ?_
  intro ε hε
  obtain ⟨O, n, adm, small, high, low⟩ := A.small_stable_tails hε
  refine ⟨O, small, ?_⟩
  have law := (A.quotient adm).bounded_weight_transfer (P.quotient_supported adm.1 high low)
    (integral O adm) (four' O) (down O)
  have eq : weightDirection (P.quotient adm.1) (A.quotientRepresentation adm) =
      fun v => traceFiltration (le_top : O ≤ ⊤) (weightDirection P ρ v) :=
    funext (A.quotient_direction adm)
  rw [eq] at law
  have keep (y : (M.subquotient O ⊤ le_top).UnitFiltration)
      (hy : y ∈ traceFiltration (le_top : O ≤ ⊤) ''
        {x : M.UnitFiltration | ∀ a, A.Admissible (x.step a)}) :
      ∀ a, (A.quotient adm).Admissible (y.step a) := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact fun a => A.quotient_admissible adm (hx a)
  exact law.restrict fun {y} hy => keep y hy

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
