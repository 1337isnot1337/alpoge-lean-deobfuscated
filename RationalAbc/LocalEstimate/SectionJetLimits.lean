import RationalAbc.LocalEstimate.FrobeniusLattice
import RationalAbc.LocalEstimate.SectionPrice
import RationalAbc.LocalEstimate.SectionProbe

/-!
# From the finite pullback laws to jet limits

On the completed section model the one-step identity uses a genuine
shift of sections. The price and the probe scale by p, after scaling
the probe input by p as well. Thus the maximizing section moves under
the shift and dilation by p. Reading its values gives the identity.

This is conditional on the section model, the three formulas realizing
the interpolator, the normalized probe and its continuity estimate,
and the finite pullback laws. The integral computation of the jet
and the four-point bound are used only when passing to the limit.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration ValuedLattice
open scoped NNReal ENNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {L : Type} [CompleteValuedLattice L] {C : Type}
  (D : SectionModel p M L C)
  (J : ProjectiveInterpolation K M.UnitFiltration (LatticeFiltration L))
  (charge : C → ℝ)
  (probe : OnePoint K → M.UnitFiltration → L → ℝ)
  (finite : C → OnePoint K → M.UnitFiltration → ℝ)
  (evaluate : ∀ v x a, (J.evaluate v x).step a = D.read v (x.step a))
  (cost : ∀ x, J.cost x = ∫⁻ a, D.price charge (x.step a))
  (readProbe : ∀ v z x, J.probe v z x = integratedDegree (probe v z) x)
  (readGen : ∀ f c v z, probe v z (D.generator f c) =
    finite c (fieldShift K p f v) ((p : ℝ≥0) ^ f • z) / (p : ℝ) ^ f)
  (control : ∀ v z x y, probe v z x - probe v z y ≤ coneNorm z * √(latticeDistance x y))
  (pullCost : ∀ c, charge (D.pull c) = (p : ℝ) * charge c)
  (pullProbe : ∀ c v z, finite (D.pull c) (fieldShift K p 1 v) ((p : ℝ≥0) • z) =
    (p : ℝ) * finite c v z)
include D charge probe finite evaluate cost readProbe readGen control pullCost pullProbe

-- Project 11 · P.M14359 · lines 74–104, P.M82523 · lines 18–24,32,
-- P.M77331 · lines 72–78 and P.M12300 · lines 85–90, exponent one
theorem one_step : J.OneStepScale p :=
  J.one_step_of_lattice_shift D.shift D.read (D.price charge) probe evaluate cost readProbe
    D.read_shift (D.price_shift charge pullCost) (D.probe_shift probe finite readGen control pullProbe)

theorem jet_limits (integral : J.IntegralJetSteps) (four : J.FourPointProbe) :
    J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p) :=
  (D.one_step J charge probe finite evaluate cost readProbe readGen control pullCost pullProbe).jet_limits
    integral four

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
