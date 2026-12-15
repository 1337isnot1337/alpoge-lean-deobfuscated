/- Reading edition
Combines the complex witness dichotomy with search criteria for entire curves to derive
the hyperbolic logarithmic height bound from bounded specialization domains.
-/

import P.Arithmetic.N.NormalizedLiftHeightDichotomy

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial V.Vojta Hyperbolic2 Brody2 LogarithmicHyperbolicReduction

theorem logarithmic_hyperbolic_reduction : LogarithmicHyperbolicReduction := by
  intro hEstimates hPG hGrowthData G hPBound g M E hMg hE F _ _ σ θ hθ y hy hCases
  rcases height_bound_or_complex_witness hEstimates hPBound hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, hBasis34, hPair15, hReduce26, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, hPair15⟩ := hPair15
  let thetaK : k := ⟨σ θ, hk⟩
  have hNonvanish : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt2 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (specializeNone thetaK P) (homogeneous_specialize_parameter thetaK ha.1) (by rw [aeval_specialize_parameter]; exact hPair15 P hP)
    rw [aeval_specialize_parameter] at h1
    exact h1
  refine hgen ?_
  rcases hCases with hCaseOne | ⟨s, a, h, hSpec99, hNonzero67, hCurve10⟩
  · exact hGrowthData k (M + 1) _ η b hCaseOne hBasis34 hNonvanish
  · refine hPG k (M + 1) _ {x | value2 (σ θ) x h = 0} η b a (specializeNone thetaK h) hCurve10 hBasis34 hNonvanish
      (homogeneous_specialize_parameter thetaK hSpec99.1) (fun x hx => by rw [aeval_specialize_parameter]; exact hx) fun h0 => hNonzero67 ?_
    have h1 := hReduce26 a (specializeNone thetaK h) (homogeneous_specialize_parameter thetaK hSpec99.1) h0
    rw [aeval_specialize_parameter] at h1
    refine (map_eq_zero σ).mp ((map_aeval_int17 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end ArithmeticCore.ProjectiveHeights2
