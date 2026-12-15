/- Reading edition
Constructs simultaneous approximants with controlled box sums and uses reduction estimates
at most good primes to bound the original distance between two elements.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Setup2
variable (w : Setup2)

theorem exists_box_sum_approx {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.isFiniteBasic (y ⊞₂ z) ∧
      IsBoundedBy (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : PrimeWeights2) (K : ℝ), 0 < K → ω.ForMostGoodPrimes ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hNormBound31⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, hErrorNonneg19, hApproxEq, hBound49⟩ := AuxiliaryTheory.PrimeCoordinates.exists_approximants_reduction_bounds w.additionLawsExistIff hy₀ hz₀ hδ hS hS'
  have hSizePos2 : 0 ≤ R := AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.nonneg2 hy₀.range (AuxiliaryTheory.PrimeCoordinates.mass_sub_eq_one _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω f hErrorNonneg19 hK (hApproxEq ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(hBound49 P).1.trans hSK, (hBound49 P).2.trans (by linarith)⟩

theorem dist_le_of_reductions_close {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeights2) (h : ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hNormBound31⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, hErrorNonneg19, hApproxEq, hBound49⟩ := AuxiliaryTheory.PrimeCoordinates.exists_approximants_reduction_bounds w.additionLawsExistIff hy₀ hz₀ hδ hS hS'
  have hSizePos2 : 0 ≤ R := AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.nonneg2 hy₀.range (AuxiliaryTheory.PrimeCoordinates.mass_sub_eq_one _)
  have hS0 : 0 ≤ S := by linarith
  have hm := PrimeWeights2.forMost_lt_of_weighted_log_sum ω f hErrorNonneg19 hK (hApproxEq ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P y x
  have hReductionEstimate := AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P x' z
  have hReducedDistBound : dist (w.A.restrictValue P y) (w.A.restrictValue P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.restrictValue P y) (w.A.restrictValue P x) (w.A.restrictValue P x') (w.A.restrictValue P z)
    rw [dist_comm x' z] at hReductionEstimate
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) ^ 2 + 8 * S * K := (hBound49 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSSq : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) := dist_nonneg
  have hDistYZNonneg : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem reduceFiltration_dist_le (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ dist x x' := by
  exact AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P x x'

theorem PathApproximation.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.PathApproximation x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.PathApproximation x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem PathApproximation.of_dist_le3 {x x' : w.A.M.F} {R B e r : ℝ} (h : w.PathApproximation x R B e) (hx : dist x x' ≤ r) :
    w.PathApproximation x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end Setup2

end ZeroEstimates
