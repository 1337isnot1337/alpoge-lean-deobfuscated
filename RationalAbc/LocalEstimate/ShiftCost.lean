import RationalAbc.LocalEstimate.Boxes
import RationalAbc.LocalEstimate.Slab
import RationalAbc.LocalEstimate.Scale

/-!
# The Gaussian contribution to the kernel estimate

Project 11, P.M43350. The coordinate argument needs a bound valid
for every subset I of coordinates already shifted. Use one reference
mass v for all I. The exponentially small coefficient lets us spend
at most v/2 over all coordinates. Truncation and the remaining error
together cost at most 3b/(2σ), where b is the number of coordinates.

This stops at the measure estimate. The subsequent comparison of cell
lengths and kernels is an additional algebraic argument.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M57609 · lines 104 and 124–128 · adapted
-- Supply the scale premise of the box estimate directly.
theorem box_measure_bounds : BoxMeasureBounds :=
  box_bounds_of_scale scale_inequalities

namespace BoxParameters

variable {B : Type} (P : BoxParameters)

-- Project 11 · P.M43350 · line 93 · adapted
-- Name the event that supplies the lower bound in P.M57609, line 47.
def innerBox : Set (PairSample B) :=
  P.truncatedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}

-- Project 11 · P.M57609 · lines 48–49 · adapted
-- Translate only the coordinates already used in the kernel argument.
def shiftedBox [DecidableEq B] (I : Finset B) : Set (PairSample B) :=
  P.truncatedStrip ∩ {ω | ∀ β,
    P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}

end BoxParameters

-- Project 11 · P.M43350 · lines 83–93, 119–125, 136–156 · adapted
-- Keep only the numerical part. Replace lengths of lifted cells by the
-- corresponding Gaussian masses, before the chain argument is applied.
theorem uniform_shift_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (hdep : ∀ l, dep l ≤ n)
    (hsizes : ScaleConditions (Fintype.card (WittCoordIdx dep)) n a e σ) :
    let b := Fintype.card (WittCoordIdx dep)
    let P := boxParameters b n a e σ
    let μ := gaussianPairs (level dep) (σ ^ 2)
    ∃ c : ℝ, (∀ I : Finset (WittCoordIdx dep),
      Real.exp (-(a - 1) ^ 2 / 4) * μ.real (P.shiftedBox I) +
        μ.real {ω | ∃ β, P.R ≤ (ω β).2} + 1 / (2 * σ) ≤ c) ∧
      massLowerBound dep n a e - 3 / 2 * (b : ℝ) / σ ≤ μ.real P.innerBox - b * c := by
  dsimp only
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  obtain ⟨v, hv, hinner, hshift, htail⟩ := box_measure_bounds ι dep n a e σ P hdep hsizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ hv
    have : 0 ≤ massLowerBound dep n a e := by
      unfold massLowerBound
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  refine ⟨c, fun I => ?_, ?_⟩
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hshift I)
      (Real.exp_pos _).le) le_rfl) le_rfl
  -- Multiplying by b still costs at most half of the reference mass.
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (WittCoordIdx dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (WittCoordIdx dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hsizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (WittCoordIdx dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (WittCoordIdx dep) : ℝ) *
      (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (WittCoordIdx dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (WittCoordIdx dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (WittCoordIdx dep) : ℝ) * (1 / σ) = Fintype.card (WittCoordIdx dep) / σ := by ring
    have e₂ : (Fintype.card (WittCoordIdx dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (WittCoordIdx dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (WittCoordIdx dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  unfold BoxParameters.innerBox
  linarith only [hv, hinner, h₃]

end RationalAbcReading.LocalEstimate
