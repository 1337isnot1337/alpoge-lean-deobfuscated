/- Reading edition
Lifts a Gram pairing lower bound holding across most good primes to the limit space using
path approximations for both elements, incurring an explicit error term depending on norms
and approximation parameters.
-/

module

public import P.ZeroEstimates.P.PlainLimitGramAndReductionBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem gram_lower_of_forMostGoodPrimes (w : ZeroEstimates.Setup2) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.PathApproximation x R B e) (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : PrimeWeights2)
    (h : ω.ForMostGoodPrimes ε fun P => b ≤ pairing2 (w.A.restrictValue P x) (w.A.restrictValue P x')) (hkAux4 : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((norm2 x + norm2 x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ pairing2 x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have hEPrimeNonneg : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := normOf_nonneg x
  have hn' := normOf_nonneg x'
  set A := norm2 x ^ 2 + norm2 x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω h hkAux4
  have hTwoBLeA : 2 * b ≤ A := by
    have h1 := le_abs_self (pairing2 (w.A.restrictValue P x) (w.A.restrictValue P x'))
    have h2 := abs_inner_le_norm_mul_norm (w.A.restrictValue P x) (w.A.restrictValue P x')
    rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at h2
    nlinarith [sq_nonneg (norm2 x - norm2 x')]
  set η := min (√(A - 2 * b)) (norm2 x + norm2 x') with hη
  have hEtaNonneg : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have hEtaSqLeASubTwoB : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ hEtaNonneg h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hEtaLeNormSum : η ≤ norm2 x + norm2 x' := min_le_right _ _
  have hReducedDistLeEta : ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ η := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [dist_sq_eq_norm_sq_sub_inner, ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce]
      linarith
    · have := dist_triangle (w.A.restrictValue Q x) 0 (w.A.restrictValue Q x')
      have e1 : dist (w.A.restrictValue Q x) 0 = norm2 x := by
        rw [← ArithmeticModel.norm_reduce Q x]; rfl
      have e2 : dist 0 (w.A.restrictValue Q x') = norm2 x' := by
        rw [dist_comm, ← ArithmeticModel.norm_reduce Q x']; rfl
      linarith
  have hd := w.dist_le_of_reductions_close hx hx' hδ hS hS' hK ω hReducedDistLeEta hε
  set errorBound := 2 * (e + e' + 4 * δ) + √(8 * S * K) with hENonneg
  have hErrorBoundNonneg : 0 ≤ errorBound := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have hDistNonneg := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + errorBound := by rw [hENonneg]; linarith [hd]
  have hDistSqLe : dist x x' ^ 2 ≤ (η + errorBound) ^ 2 := pow_le_pow_left₀ hDistNonneg hd' 2
  have hip : dist x x' ^ 2 = A - 2 * pairing2 x x' := by rw [dist_sq_eq_norm_sq_sub_inner]
  have hEtaMulErrorLe : η * errorBound ≤ (norm2 x + norm2 x') * errorBound := mul_le_mul_of_nonneg_right hEtaLeNormSum hErrorBoundNonneg
  nlinarith

end ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift
