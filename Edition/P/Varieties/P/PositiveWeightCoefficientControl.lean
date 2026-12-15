/- Reading edition
Proves coefficient control for strictly positive weights by describing valuation
conditions through finitely many sets and combining fibre and growth inputs.
-/

import P.Varieties.V.ValuationCriterionCoefficientControl

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.D

attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem coefficient_control_of_positive_weights : CoreHypotheses → logTensorOfPotentialGoodReduction → FramedHeightBoundHolds → ∀ a b, 0 < a → 0 < b → coefficientControl a b := by
  intro o fib hDetermining a b ha hb s N n d t E _ _ x ψ top hInterp hWeighted
  obtain ⟨𝒯, fin, hT⟩ := Algebraic3.exists_finite_family_iff_isGrowthFunction x ψ
  obtain ⟨p, m, τ, π, g, hgProp, hPiNeZero, ga, fr⟩ := fib s N n d a b E (ofCoeffs2 x) 𝒯 ha hb hInterp fin
    fun T q O hOValid l => ⟨_, 1, hWeighted O ((hT O hOValid).1 ⟨T, q, l⟩), (o.linearSubst4 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, hDetermining E _ t p m x ψ τ π top hgProp hPiNeZero fun O hOValid => by simpa only [hT O hOValid, Good] using fr O hOValid,
    fun α => Algebraic3.mem_adjoin_algebra_instance_irrel _ _ _ _ (ga α)⟩

end ProjectiveVarieties2.D
