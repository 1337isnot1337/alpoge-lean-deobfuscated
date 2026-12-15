/- Reading edition
Uses a Cauchy–Schwarz bound for Hermitian sums of analytic functions to show that a
positive weight of the form squareSum^k·‖g‖² is locally constant near a local maximum.
-/

import P.GeometricBounds.C.ComplexCoordinateAndPolynomialGrowthBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace WeightAnalysis

private theorem norm_sq_sum_mul_conj_le {r : ℕ} (f : Fin r → ℂ → ℂ) (z s : ℂ) :
    ‖∑ i, f i z * (starRingEnd ℂ) (f i s)‖ ^ 2 ≤ exists_lattice_matrix_factorization f s * exists_lattice_matrix_factorization f z := by
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i z‖) fun i => ‖f i s‖)
  gcongr
  simpa using norm_sum_le Finset.univ fun i => f i z * (starRingEnd ℂ) (f i s)

private theorem norm_diag_sum_eq_squareSum {r : ℕ} (f : Fin r → ℂ → ℂ) (s : ℂ) :
    ‖∑ i, f i s * (starRingEnd ℂ) (f i s)‖ = exists_lattice_matrix_factorization f s := by
  have h : ∑ i, f i s * (starRingEnd ℂ) (f i s) = (exists_lattice_matrix_factorization f s : ℝ) := by
    simp [exists_lattice_matrix_factorization, normSq2, Complex.mul_conj']
  rw [h, Complex.norm_real]
  exact Real.norm_of_nonneg (sum_norm_sq_nonneg19 _)

theorem eventually_const_of_isLocalMax {r k : ℕ} {f : Fin r → ℂ → ℂ} {g : ℂ → ℂ} {v : ℂ → ℝ} {s : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) s) (hg : AnalyticAt ℂ g s) (hWitness : ∀ᶠ z in 𝓝 s, v z = exists_lattice_matrix_factorization f z ^ k * ‖g z‖ ^ 2)
    (hpos : 0 < v s) (hmax : IsLocalMax v s) : ∀ᶠ z in 𝓝 s, v z = v s := by
  set G : ℂ → ℂ := fun z => (∑ i, f i z * (starRingEnd ℂ) (f i s)) ^ k * g z with hG
  have hs := hWitness.self_of_nhds
  have hA : 0 < exists_lattice_matrix_factorization f s ^ k := pos_of_mul_pos_left (hs ▸ hpos) (sq_nonneg _)
  have hle : ∀ᶠ z in 𝓝 s, ‖G z‖ ^ 2 ≤ exists_lattice_matrix_factorization f s ^ k * v z := by
    filter_upwards [hWitness] with z hz
    rw [hz, hG, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exact norm_sq_sum_mul_conj_le f z s
  have heq : ‖G s‖ ^ 2 = exists_lattice_matrix_factorization f s ^ k * v s := by
    rw [hs, hG, norm_mul, norm_pow, norm_diag_sum_eq_squareSum]
    ring
  have hGAnalytic : AnalyticAt ℂ G s :=
    ((Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul analyticAt_const).pow k).mul hg
  have hLocalMax : IsLocalMax (norm ∘ G) s := by
    filter_upwards [hle, hmax] with z h1 h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left h2 hA.le)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax
    (hGAnalytic.eventually_analyticAt.mono fun z hz => hz.differentiableAt) hLocalMax, hle, hmax] with z h1 h2 h3
  rw [h1, heq] at h2
  exact le_antisymm h3 (le_of_mul_le_mul_left h2 hA)

end WeightAnalysis

end ArithmeticCore.MilnorWood2.ChartCover2
