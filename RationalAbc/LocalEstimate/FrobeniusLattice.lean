import RationalAbc.LocalEstimate.FrobeniusSection
import RationalAbc.LocalEstimate.StepErrors

/-!
# Lifting a shift of the section lattice to filtrations

A value-preserving order automorphism acts on every step and hence
preserves the filtration inner product. The cost integrates a nonnegative
degree over all steps. The probe integrates a signed degree, subtracting
its value at the top below zero. Both formulas transport the pointwise
factor p without any assumption of finite cost.

The lattice automorphism and its degree laws remain inputs here.
The probe, cost and evaluation formulas identify how the teaching
interpolator is realized on this lattice.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration Coordinates.GaussianGrid
open scoped NNReal ENNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {L : Type} [CompleteValuedLattice L]

-- Project 11 · P.M03533 · line 23 and P.M68759 · lines 25–27
theorem degree_shift (τ : valuePreservingAutos L) (d d' : L → ℝ) (r : ℝ)
    (h : ∀ S, d' (τ.1 S) = r * d S) (x : LatticeFiltration L) :
    integratedDegree d' (τ • x) = r * integratedDegree d x := by
  have top : d' ⊤ = r * d ⊤ := by simpa using h ⊤
  simp only [integratedDegree, valuePreservingAutos.step_smul, h, top, ← mul_sub,
    integral_const_mul, mul_add]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K}
  (J : ProjectiveInterpolation K M.UnitFiltration (LatticeFiltration L))

-- Project 11 · P.M82523 · lines 18–24,32 and P.M77331 · lines 72–78
theorem one_step_of_lattice_shift (τ : valuePreservingAutos L)
    (ev : OnePoint K → L → M.Sub Unit) (cost : L → ℝ≥0∞)
    (probe : OnePoint K → M.UnitFiltration → L → ℝ)
    (evaluate : ∀ v x a, (J.evaluate v x).step a = ev v (x.step a))
    (charge : ∀ x, J.cost x = ∫⁻ a, cost (x.step a))
    (readProbe : ∀ v z x, J.probe v z x = integratedDegree (probe v z) x)
    (move : ∀ v S, ev (fieldShift K p 1 v) (τ.1 S) = ev v S)
    (scaleCost : ∀ S, cost (τ.1 S) = (p : ℝ≥0∞) * cost S)
    (scaleProbe : ∀ v z S, probe (fieldShift K p 1 v) ((p : ℝ≥0) • z) (τ.1 S) =
      (p : ℝ) * probe v z S) : J.OneStepScale p := by
  refine J.one_step_of_section_shift (MulAction.toPerm τ)
    (valuePreservingAutos.coneInner_smul_pair τ) ?_ ?_ ?_
  · intro x
    change J.cost (τ • x) = _
    rw [charge, charge]
    exact (lintegral_congr (fun a => scaleCost (x.step a))).trans
      (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _))
  · intro v z x
    rw [readProbe, readProbe]
    exact degree_shift τ _ _ _ (scaleProbe v z) x
  · intro v x
    apply LatticeFiltration.ext
    funext a
    rw [evaluate, evaluate]
    exact move v (x.step a)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
