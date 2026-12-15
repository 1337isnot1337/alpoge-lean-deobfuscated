import RationalAbc.LocalEstimate.SectionJetLimits
import RationalAbc.LocalEstimate.PullbackDegree
import RationalAbc.LocalEstimate.PullbackProbe

/-!
# Jet limits from the residue decompositions

Both finite calculations split by exponents modulo p. For the cost,
only the lengths of the pieces enter. For the probe, a length p m
test at the shifted point reads the m old indices p j + r separately
for each residue. This theorem uses these two decompositions to
supply the scaling laws on the generators.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration ValuedLattice
open scoped NNReal ENNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {L : Type} [CompleteValuedLattice L] {C : Type}

-- The two decompositions are P.M11309:18 and P.M05482:129–131.
-- The normalization of the probe is P.M57330:31–32, P.M84529:17–23.
theorem jet_limits_of_residues (D : SectionModel p M L C)
    (J : ProjectiveInterpolation K M.UnitFiltration (LatticeFiltration L))
    (B : C → ℕ → ℝ) (T : C → OnePoint K → Pullback.Tests M)
    (probe : OnePoint K → M.UnitFiltration → L → ℝ)
    (finite : C → OnePoint K → M.UnitFiltration → ℝ)
    (evaluate : ∀ v x a, (J.evaluate v x).step a = D.read v (x.step a))
    (cost : ∀ x, J.cost x = ∫⁻ a, D.price (fun c => Pullback.degree (B c)) (x.step a))
    (readProbe : ∀ v z x, J.probe v z x = integratedDegree (probe v z) x)
    (readGen : ∀ f c v z, probe v z (D.generator f c) =
      finite c (fieldShift K p f v) ((p : ℝ≥0) ^ f • z) / (p : ℝ) ^ f)
    (control : ∀ v z x y, probe v z x - probe v z y ≤ coneNorm z * √(latticeDistance x y))
    (splitB : ∀ c e, B (D.pull c) e = ∑ r : Fin p, B c (Pullback.width p r e))
    (bounded : ∀ c, BddAbove (Set.range fun e => B c (e + 1) - B c e))
    (splitT : ∀ c v m X, T (D.pull c) (fieldShift K p 1 v) (p * m) X =
      ∑ r : Fin p, T c v m (fun j => X (p * j + r)))
    (integrable : ∀ c v m z, Integrable fun a =>
      Pullback.profile (T c v) m z a - Pullback.profile (T c v) m 0 a)
    (limit : ∀ c v, Pullback.ReadsProbe (T c v) (finite c v))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe) :
    J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p) := by
  have hp := (Fact.out : p.Prime).pos
  refine D.jet_limits J (fun c => Pullback.degree (B c)) probe finite evaluate cost readProbe
    readGen control ?_ ?_ integral four
  · exact fun c => Pullback.degree_eq hp (splitB c) (bounded c)
  · exact fun c v => Pullback.probe_eq hp (splitT c v) (integrable c v) (limit c v)
      (limit (D.pull c) (fieldShift K p 1 v))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
