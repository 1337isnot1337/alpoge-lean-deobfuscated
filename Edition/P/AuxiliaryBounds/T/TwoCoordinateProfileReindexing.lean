/- Reading edition
Constructs matching two-coordinate reindexings, tracks Galois weight sums, and derives
interlacing, agreement and defect bounds from a single rectangle change.
-/

module
public import P.AuxiliaryBounds.T.TwoCoordinateFamilyReindexing
public import P.AuxiliaryBounds.P.PairMergingForCopyFamilies
public import P.AuxiliaryBounds.R.ReindexedCombinedPointValidity
public import P.AuxiliaryBounds.S.StepProfileDifferenceBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

variable {c₂ cF : ℕ} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem exists_merge_witness (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hν : (Fintype.card ν : ℝ) ≤ cardBound ^ 4 + 2)
    {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers x) (τ : L ≃ₐ[ℚ] L) {betaScale2 : ℝ} (hScaleLower14 : g.β ≤ betaScale2) (hActUpper : betaScale2 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (hEval13 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y),
      MatchesReindexedFamily x y hxy X a τ betaScale2 frame4 := by
  exact PairMerging.exists_merge_witness K hc hc₂ hK hν hX hxy hQ τ hScaleLower14 hActUpper hint hEval13 heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {betaScale2 : ℝ}
  {frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)}

theorem good_combined_point_update (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hX : Uniform2 fun o γ => X γ o)
    (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) {o : ℝ} (Λ : w.StructuralData sc ν AlgNumbers a o) (X' : SampleDomain → ResidueVector w.D (AlgNumbers x)) (hX' : Uniform2 X') :
    w.IsGoodCombinedPoint sc frame4.a (fun α => α.elim (w.galoisIntegerLift 1 X') fun γ => w.galoisIntegerLift 1 (frame4.U γ))
      (Λ.point2 (Function.update X x X')) := by
  exact HasRationalApprox.good_combined_point_update K hK hX hSumHeightLe Λ X' hX'

open scoped Classical in
theorem good_combined_point_swap (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hX : Uniform2 fun o γ => X γ o)
    (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.StructuralData sc ν AlgNumbers a' o') :
    w.IsGoodCombinedPoint sc (frame4.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) frame4.V (Λ'.point2 X) := by
  exact HasRationalApprox.good_combined_point_swap K hK hX hSumHeightLe ha' Λ'

theorem totalWeight_none_eq_moment_x (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) :
    ∑ τ', totalWeight5 sc.n (frame4.a (none, τ')) = Setup2.galoisMomentSum sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := hSumHeightLe
  simp [hA, optionOtherIndicesEquiv, Setup2.galoisMomentSum]

theorem totalWeight_inr_eq_moment_y (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) :
    ∑ τ', totalWeight5 sc.n (frame4.a (some (.inr ()), τ')) = Setup2.galoisMomentSum sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := hSumHeightLe
  simp [hA, optionOtherIndicesEquiv, Setup2.galoisMomentSum]

theorem totalWeight_inl_eq_remaining_moments (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) :
    ∑ γ : OtherIndices2 x y, ∑ τ', totalWeight5 sc.n (frame4.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, Setup2.galoisMomentSum sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := hSumHeightLe
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, optionOtherIndicesEquiv, Setup2.galoisMomentSum]
  · infer_instance

variable {lo hi : ℝ}

theorem interlace_of_singleRectangleChange (h : singleRectangleChange (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [RectangleRepresentation.toBoundedStep]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem eq_off_of_singleRectangleChange (h : singleRectangleChange (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem band_gap_bound_of_window (h : singleRectangleChange (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (hScaleLower14 : g.β ≤ betaScale2)
    (hActUpper : betaScale2 ≤ lo ∨ betaScale2 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact StepDifference.band_gap_bound_of_window h hT hlo hScaleLower14 hActUpper

theorem window_property_of_activity (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) (h : singleRectangleChange (g := g) a x y τ lo hi) : frame4.IntervalBounds2 lo hi := by
  exact StepDifference.window_property_of_activity hSumHeightLe h

theorem firstDefect_le_weight_mul_hi (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) (h : singleRectangleChange (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : frame4.D₁ ≤ frame4.betaScale2 * hi := by
  exact StepDifference.firstDefect_le_weight_mul_hi hSumHeightLe h hlo

end ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing
