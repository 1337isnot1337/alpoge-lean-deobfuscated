/- Reading edition
Deduces the Riemann hypothesis for Dirichlet L-functions from the internal Riemann
hypothesis for Dedekind zeta functions, by passing to the cyclotomic field of the modulus.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.C.CyclotomicZetaFactorization
import P.SpecialSubvarieties.B.BadPrimeEulerProductAnalytic
import P.SpecialSubvarieties.A.AnalyticContinuationUniqueness

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem dirichlet_grh_of_internal_erh (h : internalERH) : dirichletGRH := by
  intro N _ χ s hs0 hs1 hLFunctionZero
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, hZCondition, hZIdentity, hProps⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * badEulerFactor N K t) {(1 : ℂ)}ᶜ :=
    (hZCondition.mul (differentiable_badEulerProduct (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have hZProductIdentity : ∀ t : ℂ, 1 < t.re →
      Z t * badEulerFactor N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [hZIdentity t ht, mul_assoc, dedekindZeta_mul_badEuler_eq_prod_LFunction (N := N) (K := K) ht]
  have key := eq_off_point_of_eq_right_halfplane hF hG hZProductIdentity (s := s) hs
  have hLProductZero : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) hLFunctionZero
  simp only [hLProductZero, mul_zero] at key
  rcases mul_eq_zero.mp key with hZZero | hB
  · exact hProps s hs0 hZZero
  · exact absurd hB (badEulerProduct_ne_zero (K := K) hN hs0)

end PairBounds2

end Deduction2
