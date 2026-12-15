/- Reading edition
Shows that Gaussian-distributed elements are matched-generated and that the sum of
weighted supports of nondegenerate mod p random variables with admissible weights is
matched-generated for p at least three.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.PrimeCoordinates.W.WeightedSupportGaussianMomentsPart2
import P.CoordinateModels.S.SteinIdentityGaussianSumPart2

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

private theorem matchedGenerated_of_gaussian {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {c : ℝ≥0}
    (h : y.extendedGroupLaw = gaussianReal 0 c) : MatchedGenerated y := by
  have sq : norm2 y ^ 2 = c := by
    rw [Filtration2.norm_sq_eq_integral_sq, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [MatchedGenerated, h, sq, Real.toNNReal_coe]

theorem matchedGenerated_weightedSupportSum (D : WeightedSupportSystem W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    MatchedGenerated (coneSum Finset.univ fun α => D.digitPartition (γ α) (E α)) := by
  set y := coneSum Finset.univ fun α => D.digitPartition (γ α) (E α)
  have : IsProbabilityMeasure y.extendedGroupLaw :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Filtration2.distribution_univ y).trans W.mass)⟩
  refine matchedGenerated_of_gaussian (eq_gaussian_of_stein_identity (c := ⟨∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.gaussian_moments_and_box hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact weightedSupportSum_stein_identity D hγ hE hp h

end AuxiliaryTheory.CoordinateModels
