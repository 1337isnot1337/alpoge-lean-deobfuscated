/- Reading edition
Establishes separability outside finitely many specializations for monic irreducible
polynomials of positive degree and applies it to plane relations with consecutive pole
orders.
-/

import P.GeometricBounds.P.PlanePolynomialSubstitutionKernel

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

private theorem eventually_separable_of_irreducible {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun hNotRoot => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ hNotRoot, C_1]

theorem eventually_separable_plane_fiber (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) (hu : residualTerm u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have hKer : RingHom.ker (subst φ f) = Ideal.span {planePolynomial u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, subst_eq_zero_iff_planePolynomial_dvd hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (planePolynomial u) :=
    (Ideal.span_singleton_prime (planePolynomial_monic hk u).ne_zero).1 (hKer ▸ RingHom.ker_isPrime _)
  simpa only [planePolynomial_map_eval] using eventually_separable_of_irreducible (planePolynomial_monic hk u)
    ((planePolynomial_natDegree hk u).trans_ne hk.ne') hp.irreducible

end ArithmeticCore.MilnorWood2.LaurentBasics
