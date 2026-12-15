import RationalAbc.LocalEstimate.GaussianRegression

/-!
# Regression for the two coordinates of a threshold

Reading edition of project 11, P.M86419, lines 101–109 and 147–153.
The last theorem separates the probability calculation in lines 178–190
from the construction of the joint law on cells. It assumes κ > 0, a
centered Gaussian law for each linear combination and the covariance
identities. The application to the lattice supplies these hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.LocalEstimate

variable {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {κ : ℝ}

-- Project 11 · P.M86419 · lines 101–109
-- Only the two coordinates of the selected pair enter the predictor.
def pairPredictor (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

theorem pairPredictor_apply (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, pairPredictor j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [pairPredictor, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

-- Project 11 · P.M86419 · lines 147–153
-- The explained variance falls short of (4j + 2) κ by 2κ · j / (j + 1).
-- In particular the residual is zero at level zero.
theorem pairPredictor_variance (β : σ) :
    ∑ q, pairPredictor j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, pairPredictor_apply]
  simp [pairPredictor]
  field_simp
  ring

-- Project 11 · P.M86419 · lines 178–190 · adapted
-- Supply the covariance identities as hypotheses. The measure is already
-- expressed in the flattened coordinates, before pulling back to a cell.
theorem pair_threshold_tail (μ : Measure ((σ × Bool → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    (β : σ) (pos : 0 < κ) {cov : σ × Bool → σ × Bool → ℝ}
    {cross : σ × Bool → ℝ} {total : ℝ}
    (hCov : ∀ q q', cov q q' = if q = q' then (j q.1 + 1) * κ else 0)
    (hCross : ∀ q, cross q = pairPredictor j β q * ((j q.1 + 1) * κ))
    (hTotal : total = (4 * j β + 2) * κ)
    (law : ∀ (a : σ × Bool → ℝ) (b : ℝ), μ.map (fun q => ∑ i, a i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, ∑ k, a i * a k * cov i k +
        2 * b * ∑ i, a i * cross i + b ^ 2 * total).toNNReal)
    {A : Set (σ × Bool → ℝ)} (hA : MeasurableSet A) {c s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ A, x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) + s ≤ c) :
    μ.real (A ×ˢ Set.Ici c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * (μ.map Prod.fst).real A := by
  have fraction_bounds : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := joint_gaussian_tail μ (v := fun q => (j q.1 + 1) * κ) (r := pairPredictor j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [pairPredictor_variance]; nlinarith [fraction_bounds.1]) (by positivity)
    (by rw [pairPredictor_variance]; nlinarith [fraction_bounds.2])
    (fun c b => by simpa only [hCov, hCross, hTotal, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA hs (a := c) fun x hx => by rw [pairPredictor_apply]; exact h _ hx
  rwa [show 2 * (2 * κ) = 4 * κ by ring] at tail

end RationalAbcReading.LocalEstimate
