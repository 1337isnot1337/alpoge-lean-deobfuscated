import RationalAbc.LocalEstimate.ChartEnergy
import RationalAbc.LocalEstimate.WindowShift
import RationalAbc.LocalEstimate.WindowTransfer

/-!
# The finite window estimate for the reference triple

Round the three magnified inputs. At infinity translate by one before
rounding, so the steps indexed by m and 1 − m remain complementary.
The constraint length bound of integral_chart controls total column
loss by the energy difference at node 1. This proves the estimate in
WindowTransfer. Integral jet steps, limits, four-point tests, fixed
values, opposition and atomlessness are still explicit hypotheses
of the final transfer theorem.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M53369 · lines 113–161 at node 1
-- P.M17080 lines 175–191 supplies the energy comparison by summing
-- the dimension jumps. Here the one-sided comparison suffices.
theorem SampledTriple.finite_window_bound [Infinite K] [DecidableEq K] [DecidableEq (OnePoint K)]
    [CharP K p] [Algebra (ZMod p) K] {Y : Type} [MetricSpace Y] [MetricCone Y]
    (S : SampledTriple M) (J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y)
    (integral : J.IntegralJetSteps) (D : OnePoint (ZMod p) → M.UnitFiltration)
    (zero : D (0 : ZMod p) = S.L₀) (one : D (1 : ZMod p) = S.L₁) (inf : D OnePoint.infty = S.L') :
    S.FiniteWindowBound p (windowEnergy J (primeNodes K p) D) := by
  apply S.finite_bound
  intro Λ hΛ R
  let T := S.rounded hΛ R
  let e := primeNodes K p
  let N := (referenceNodes p).map e
  let z := roundedInput e D Λ R
  have hs : N.card = 3 := (Finset.card_map _).trans referenceNodes_card
  have levels : ∀ v ∈ N, IntegralLevels (z v) R := fun _ _ => integral_clipRound _ _
  have z₀ : z (e (0 : ZMod p)) = T.x₀ := by
    simp [z, roundedInput, leftInverse_invFun e.injective _, zero, T, rounded]
  have z' : z (e OnePoint.infty) = T.x' := by
    simp [z, roundedInput, leftInverse_invFun e.injective _, inf, T, rounded]
  have z₁ : z (e (1 : ZMod p)) = T.x₁ := by
    simp [z, roundedInput, leftInverse_invFun e.injective _, one, T, rounded]
  let nodes : Fin 3 → OnePoint K := ![e (0 : ZMod p), e OnePoint.infty, e (1 : ZMod p)]
  have mem : ∀ v, nodes v ∈ N := by
    intro v
    fin_cases v <;> simp [N, nodes, referenceNodes]
  have inputs : ∀ v, z (nodes v) = ![T.x₀, T.x', T.x₁] v := by
    intro v
    fin_cases v
    exacts [z₀, z', z₁]
  have atZero : nodes 0 = ((0 : K) : OnePoint K) := by
    change ((algebraMap (ZMod p) K 0 : K) : OnePoint K) = _
    rw [map_zero]
  have atOne : nodes 2 = ((1 : K) : OnePoint K) := by
    change ((algebraMap (ZMod p) K 1 : K) : OnePoint K) = _
    rw [map_one]
  obtain ⟨y, hy, hm, hn, dim⟩ := integral_chart J integral z (e (1 : ZMod p)) hs levels
  have moment : y.firstMoment = T.x₀.firstMoment + T.x'.firstMoment + T.x₁.firstMoment := by
    rw [hm, Finset.sum_map]
    simp [referenceNodes, z₀, z', z₁, add_assoc, add_comm, add_left_comm]
  have result := T.lossSum_le_energy hy moment (fun n _ =>
    (dim n).trans (length_mono (T.constraints_le_jets z nodes mem inputs atZero rfl atOne n)))
  rw [hn] at result
  unfold windowEnergy
  rw [one]
  exact result

-- Project 11 · P.M81604 · lines 18–29, P.M93192 · lines 58–63
-- followed by the transfer argument at P.M35418 lines 29–36.
theorem transfer_of_reference_nodes [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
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
    (integralBase : J.IntegralJetSteps) :
    J.TransferLaw (primeNodes K p) (fun v => D (invFun (primeNodes K p) v)) (tripleBackground D) := by
  refine transfer_of_window_bound Q limits down four four' integral D opp fixed zero one integralBase ?_
  intro j G cuts
  exact (referenceTriple D opp zero j G cuts).finite_window_bound J integralBase D rfl rfl rfl

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
