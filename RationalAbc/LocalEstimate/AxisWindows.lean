import RationalAbc.LocalEstimate.ThreeNodeAxis
import RationalAbc.LocalEstimate.NormalizedLines
import RationalAbc.LocalEstimate.WindowEnergy
import RationalAbc.LocalEstimate.WindowConclusion

/-!
# The sampled window argument at the first coordinate pair

Archive P.M54925:18–37 and P.M11445:84–85. At each precision j take the
integer resolution of the first pair given by the floor of pʲ times the
spectral coordinate. The lower cut is a priori a strict cut. Since the
upper distribution has no atoms, comparison of complementary lengths
identifies it with the closed cut of the opposite filtration.

Only the endpoints must be opposite. For the middle input, the slope-one
span, we need a fixed value at the middle node. Under the jet and probe
hypotheses the window estimate acts on this filtration by the binomial
diagonal of the integer resolution.
-/

noncomputable section
open Function Filter RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace LatticeFiltration

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)

/-- Here interpolate builds a section via J.sectionOf. The evaluate field
calls J.interpolate, which evaluates that section at a specified point. -/
def interpolationOperations : FrameOperations.{0} Ω where
  Target := Y
  interpolate := J.sectionOf
  evaluate := J.interpolate

namespace AxisWindows

variable (N : OppositePair Ω) (y : Ω.UnitFiltration)
-- primeFrameNode p is definitionally primeNodes (PrimeFieldClosure p) p.
def axisData (v : OnePoint (ZMod p)) : Ω.UnitFiltration :=
  atThreeNodes N.up y N.down (primeFrameNode p v)

theorem zero : axisData N y (0 : ZMod p) = N.up := by
  have e : primeFrameNode p (0 : ZMod p) = (0 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rw [axisData, e, atThreeNodes, ite_eq_left rfl]

theorem one : axisData N y (1 : ZMod p) = y := by
  have e : primeFrameNode p (1 : ZMod p) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rw [axisData, e]
  simp [atThreeNodes]

theorem infinity : axisData N y OnePoint.infty = N.down := by
  change atThreeNodes N.up y N.down OnePoint.infty = _
  simp [atThreeNodes]

theorem nodeSet :
    (referenceNodes p).map (primeNodes (PrimeFieldClosure p) p) = threeNodes p := by
  classical
  have e₀ : primeNodes (PrimeFieldClosure p) p (0 : ZMod p) = (0 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
  have e₁ : primeNodes (PrimeFieldClosure p) p (1 : ZMod p) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  have einf : primeNodes (PrimeFieldClosure p) p OnePoint.infty = OnePoint.infty := rfl
  ext v
  simp [referenceNodes, threeNodes, e₀, e₁, einf]

theorem fixed_middle
    (fix : (interpolationOperations J).triple N.up y N.down (1 : PrimeFieldClosure p) = y) :
    J.interpolate ((referenceNodes p).map (primeNodes (PrimeFieldClosure p) p))
      (fun v => axisData N y (invFun (primeNodes (PrimeFieldClosure p) p) v))
      (primeNodes (PrimeFieldClosure p) p (1 : ZMod p)) = axisData N y (1 : ZMod p) := by
  let e := primeNodes (PrimeFieldClosure p) p
  have e₁ : e (1 : ZMod p) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  refine (J.interpolate_congr _ _ (atThreeNodes N.up y N.down) _ ?_).trans ?_
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    rw [leftInverse_invFun (primeNodes (PrimeFieldClosure p) p).injective u] <;> rfl
  · rw [nodeSet, one, show primeNodes (PrimeFieldClosure p) p (1 : ZMod p) = (1 : PrimeFieldClosure p) from e₁]
    exact fix

variable (atomless : ∀ a, N.up.distribution {a} = 0)

def sampled (j : ℕ) (G : IntegerResolution Ω)
    (cuts : ∀ i : ℤ, G.atLeast i = N.up.step (i / (p : ℝ) ^ j) ∧
      G.below i = N.down.step (-(i / (p : ℝ) ^ j))) : SampledTriple Ω :=
  ⟨N.up, N.down, y, G, 1 / p ^ j, fun a => N.opposite.isCompl_of_no_atom (atomless a),
    fun i => by rw [(cuts i).1, mul_one_div], fun i => by rw [(cuts i).2, mul_one_div]⟩

theorem binomial_bound [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (fix : (interpolationOperations J).triple N.up y N.down (1 : PrimeFieldClosure p) = y)
    (ha : ∀ a, N.up.distribution {a} = 0) (j i : ℕ) :
    MapsSteps (N.spectralEval fun a => chooseWeight (PrimeFieldClosure p) (-1) (-1) i
      (floorIndex p j a)) y y (i / (p : ℝ) ^ j) := by
  intro β
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_floor_resolution (Fact.out : p.Prime).ne_zero j
  have compl := fun a => N.opposite.isCompl_of_no_atom (ha a)
  have lower : ∀ l : ℤ, G.below l = N.down.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine ValuedSpace.eq_of_le_of_length_ge
      ((lt l).trans_le (iSup₂_le fun b hb => N.down.anti (le_of_lt hb))) ?_
    linarith [length_add_of_isCompl (compl (l / (p : ℝ) ^ j)),
      length_add_of_isCompl (ge l ▸ G.isCompl_atLeast_below l)]
  let S := sampled N y ha j G (fun l => ⟨ge l, lower l⟩)
  let e := primeNodes (PrimeFieldClosure p) p
  have scale := limits.primeScale integral four e (inverseFrobenius_fixed (PrimeFieldClosure p) p)
  have linear := linear_windowEnergy_middle J e (axisData N y) four scale (fixed_middle J N y fix)
  rw [← fn (chooseWeight (PrimeFieldClosure p) (-1) (-1) i), ← mul_one_div]
  exact S.binomial_shift p (windowEnergy J e (axisData N y))
    (S.finite_window_bound J integral (axisData N y) (zero N y) (one N y) (infinity N y)) linear (j := j) rfl ha i β

end AxisWindows

namespace WeightedFrame

variable (X : WeightedFrame m Ω κ (interpolationOperations J))

/-- The frame gives atomlessness. TripleCompatibility and the residue law
supply the middle fixed value for the window argument. -/
theorem axisBinomial_of_windows [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (laws : (interpolationOperations J).TripleCompatibility) : X.AxisBinomial :=
  AxisWindows.binomial_bound J (X.singlePair 0) (TwoCoordinates.slopeSpan X 0 1 1)
    limits integral four (TwoCoordinates.axisEvaluation_one X zero_ne_one laws)
    (TwoCoordinates.singlePair_no_atoms X 0)

theorem normalizedLines_of_windows [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (laws : (interpolationOperations J).TripleCompatibility) : X.NormalizedLines :=
  X.normalizedLines_of_binomial (X.axisBinomial_of_windows J limits integral four laws)

end WeightedFrame
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
