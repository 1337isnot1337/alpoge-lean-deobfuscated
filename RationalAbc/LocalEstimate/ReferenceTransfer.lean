import RationalAbc.LocalEstimate.ReferenceFlags
import RationalAbc.LocalEstimate.WeightTransfer

/-!
# Passing from the three sampled flags to transfer

For the limiting transfer law, TripleApproximation needs the
four-point probe and the three-node fixed-point law upstairs.
At every mesh, ReferenceFlags provides the sampled steps and
admissible backgrounds. WeightTransfer gives a law on that mesh
without a weight cutoff, by passage to small quotients.
Assume pairwise opposition, atomless D(0) and D(1), third-flag
actions on every mesh, jet limits and probes upstairs and on all
quotients, and integral jet steps on all quotients. The last input
is used only for subspaces admissible at the mesh in question.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M93192 · lines 86–91
theorem WeightAction.zero_admissible {P : IntegerResolution M}
    {ρ : Matrix.SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
    (A : WeightAction P ρ) (a : ℝ) : A.Admissible ((0 : M.UnitFiltration).step a) := by
  rw [LatticeFiltration.step_zero]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  exact ⟨fun _ => (Sub.mapEnd_bot _).le, fun _ => ⟨(Sub.mapEnd_bot _).le, (Sub.mapEnd_bot _).le⟩⟩

-- Project 11 · P.M93192 · lines 109–128 and P.M35418 · lines 29–36
theorem transfer_of_third_flags [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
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
    (build : ∀ (j : ℕ) (P : IntegerResolution M),
      (∀ i : ℤ, P.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j)) →
      (∀ i : ℤ, P.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))) →
      RealizesThirdFlag P (fun i => (D (1 : ZMod p)).step (i / (p : ℝ) ^ j))) :
    J.TransferLaw (primeNodes K p) (fun v => D (invFun (primeNodes K p) v)) (tripleBackground D) := by
  refine TransferLaw.of_reference_steps four (referenceNodes p) referenceNodes_card ?_ ?_
  · intro s
    rw [leftInverse_invFun (primeNodes K p).injective s]
    exact fixed s
  intro j
  obtain ⟨P, ρ, A, keep, steps⟩ := sampled_flags D opp zero one j (build j)
  exact ⟨WeightAction.weightDirection P ρ, _, A.weight_transfer Q limits down four four' (fun O _ => integral O),
      A.zero_admissible, fun {y} hy => keep y hy, steps⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
