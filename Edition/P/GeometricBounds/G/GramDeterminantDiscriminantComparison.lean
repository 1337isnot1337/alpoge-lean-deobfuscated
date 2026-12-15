/- Reading edition
Compares the trace Gram matrix of a module basis with the monic discriminant polynomial of
a plane presentation, and shows the power-basis change determinant is nonzero at separable
values.
-/

import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : WeightedPlaneAndMonicCoefficients k d}

theorem gram_eq_const_mul_monic_poly_eval (hF : PlaneEquationFacts) (hD : DiscriminantFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hu : IsPlaneModel2 φ f u)
    {b e : Fin k → A} (hb : IsPolyBasis φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (periodPoints2 φ T).ncard = k → traceGramDet φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * traceGramDet φ b T = c * (monicPolyOfCoeffs u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := exists_fiberBasisData hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, hSpanD, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, hcDvd⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * monicPolyOfCoeffs u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := hSpanD b e M T he
      rw [hg T (H.fiber_ncard_of_separable hT), hcDvd T (H.fiber_ncard_of_separable hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (monicPolynomial_monic _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [hcDvd T (H.fiber_ncard_of_separable hT), ← mul_assoc, h₂]

theorem power_basis_det_eval_ne_zero (hF : PlaneEquationFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hu : IsPlaneModel2 φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := exists_fiberBasisData hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := exists_injective_fiber_enumeration hk (H.fiber_ncard_of_separable hT)
  have hm : ∀ i, w i ∈ periodPoints2 φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (eval_det_eq_det_eval_mul hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end ArithmeticCore.MilnorWood2.LaurentBasics
