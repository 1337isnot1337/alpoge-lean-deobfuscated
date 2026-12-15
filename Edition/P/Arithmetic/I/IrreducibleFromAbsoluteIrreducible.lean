/- Reading edition
Proves that a bivariate rational polynomial irreducible over ℂ is irreducible over ℚ, by
showing coefficientwise base change reflects units and so is a local homomorphism.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace AbsIrreducibleImpliesIrreducible

theorem isUnit_of_map_isUnit {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have hpConst : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero hpConst, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem isUnit_of_complex_cast (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem complex_map_isLocalHom : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := isUnit_of_map_isUnit _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (isUnit_of_map_isUnit _ (algebraMap ℚ ℂ).injective isUnit_of_complex_cast) p h

end AbsIrreducibleImpliesIrreducible

theorem irreducible_of_abs_irreducible : AbsIrreducibleImpliesIrreducible := fun G hG => by
  have := AbsIrreducibleImpliesIrreducible.complex_map_isLocalHom
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
