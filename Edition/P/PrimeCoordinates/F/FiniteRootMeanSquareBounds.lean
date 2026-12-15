/- Reading edition
Defines the root mean square of a finite real family and proves monotonicity, nonnegative
homogeneity, the triangle inequality and an error estimate.
-/

module

public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

variable {ι : Type} [Fintype ι]

def rootMeanSquare (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem root_mean_square_nonneg (f : ι → ℝ) : 0 ≤ rootMeanSquare f := Real.sqrt_nonneg _

theorem root_mean_square_sq (f : ι → ℝ) : rootMeanSquare f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem root_mean_square_le_of_mean_sq_le {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : rootMeanSquare f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem root_mean_square_mono {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : rootMeanSquare f ≤ rootMeanSquare g :=
  root_mean_square_le_of_mean_sq_le (root_mean_square_nonneg g) <| (root_mean_square_sq g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem root_mean_square_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : rootMeanSquare (fun _ : ι => c) = c := by
  rw [rootMeanSquare, Fintype.expect_const, Real.sqrt_sq hc]

theorem root_mean_square_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : rootMeanSquare (fun i => c * f i) = c * rootMeanSquare f := by
  simp_rw [rootMeanSquare, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem root_mean_square_add_le (f g : ι → ℝ) : rootMeanSquare (fun i => f i + g i) ≤ rootMeanSquare f + rootMeanSquare g := by
  refine root_mean_square_le_of_mean_sq_le (add_nonneg (root_mean_square_nonneg f) (root_mean_square_nonneg g)) ?_
  have hc : 𝔼 i, f i * g i ≤ rootMeanSquare f * rootMeanSquare g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, root_mean_square_sq, root_mean_square_sq]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem root_mean_square_le_with_error [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : rootMeanSquare f ≤ rootMeanSquare g + (c + rootMeanSquare e) := by
  have := root_mean_square_add_le (fun _ : ι => c) e
  rw [root_mean_square_const hc] at this
  exact (root_mean_square_mono h₀ h).trans ((root_mean_square_add_le g _).trans (add_le_add_right this _))

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
