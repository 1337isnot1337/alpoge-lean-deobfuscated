/- Reading edition
Uses the quartic H = x⁴+x³+x²+x+1 to show that H² + 4x⁴ is monic of degree eight and
squarefree over ℚ. It checks an admissibility condition and uses the example to build a
global model.
-/

import P.SurfaceInequalities.O.OcticHyperellipticModelExists
import P.SurfaceInequalities.G.GenusLowerBoundFromForms
import P.SurfaceInequalities.R.RationalCurveModelExistence
import P.SurfaceInequalities.P.PolynomialAlgebraOverSimpleAdjoin
import P.SurfaceInequalities.H.HyperellipticModelGluing

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open SmoothCurveData hiding X H
open Polynomial NumberField EquivariantFiltrationPair
namespace Surfaces

def H (R : Type) [CommRing R] : R[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem square_add_four_mul_pow_four_expansion (R : Type) [CommRing R] : H R ^ 2 + 4 * X ^ 4 =
    X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 + 9 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  unfold H; ring

theorem poly_monic_natDegree_eight (R : Type) [CommRing R] [Nontrivial R] :
    (H R ^ 2 + 4 * X ^ 4).Monic ∧ (H R ^ 2 + 4 * X ^ 4).natDegree = 8 := by
  rw [square_add_four_mul_pow_four_expansion]
  exact ⟨by monicity!, by compute_degree!⟩

theorem poly_squarefree_rat : Squarefree (H ℚ ^ 2 + 4 * X ^ 4) := by
  refine Separable.squarefree ⟨C 103240⁻¹ * (102728 * X ^ 0 + (-158184) * X ^ 1 + 70222 * X ^ 2 + 222 * X ^ 3 + (-3042) * X ^ 4 + (-10666) * X ^ 5 + 33832 * X ^ 6),
    C 103240⁻¹ * (256 * X ^ 0 + (-24404) * X ^ 1 + 40657 * X ^ 2 + (-18668) * X ^ 3 + (-1168) * X ^ 4 + (-608) * X ^ 5 + 276 * X ^ 6 + (-4229) * X ^ 7), ?_⟩
  have h : (C 103240⁻¹ : ℚ[X]) * 103240 = 1 := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have d : derivative (H ℚ ^ 2 + 4 * X ^ 4) =
      8 * X ^ 7 + 14 * X ^ 6 + 18 * X ^ 5 + 20 * X ^ 4 + 36 * X ^ 3 + 12 * X ^ 2 + 6 * X + 2 := by
    rw [square_add_four_mul_pow_four_expansion]
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat,
      map_natCast]
    push_cast
    ring
  rw [d, square_add_four_mul_pow_four_expansion]
  linear_combination h

theorem cyclotomic_pair_admissible (R : Type) [CommRing R] : HasNondegenerateNodes (H R) (X ^ 4) := by
  intro k _ _ _ x v e1 e2 hEqA hEqB
  have d1 : derivative (H R) = 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
    simp only [H, derivative_add, derivative_X_pow, derivative_X, derivative_one, map_natCast]
    push_cast
    ring
  have d2 : derivative (derivative (H R)) = 12 * X ^ 2 + 6 * X + 2 := by
    simp only [d1, derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat,
      map_natCast]
    push_cast
    ring
  have d3 : derivative (X ^ 4 : R[X]) = 4 * X ^ 3 := by
    simp only [derivative_X_pow, map_natCast]
    push_cast
    ring
  have hSecondDeriv : derivative (derivative (X ^ 4 : R[X])) = 12 * X ^ 2 := by
    simp only [d3, derivative_mul, derivative_ofNat]
    simp only [derivative_X_pow, map_natCast]
    push_cast
    ring
  rw [hSecondDeriv, d2, d1] at hEqB
  rw [d3, d1] at hEqA
  simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] at e1 e2 hEqA hEqB
  have a0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ^ 2 + 4 * x ^ 4 = 0 := by
    linear_combination (2 * v + (x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) * e2 - 4 * e1
  have a1 : 8 * x ^ 7 + 14 * x ^ 6 + 18 * x ^ 5 + 20 * x ^ 4 + 36 * x ^ 3 + 12 * x ^ 2 + 6 * x + 2 = 0 := by
    linear_combination 2 * (4 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1) * e2 - 4 * hEqA
  have a2 : 56 * x ^ 6 + 84 * x ^ 5 + 90 * x ^ 4 + 80 * x ^ 3 + 108 * x ^ 2 + 24 * x + 6 = 0 := by
    linear_combination 2 * hEqB + 2 * (12 * x ^ 2 + 6 * x + 2) * e2
  have two : (2 : k) = 0 := by
    linear_combination ((-358) * x ^ 0 + 8 * x ^ 1 + (-332) * x ^ 2 + 300 * x ^ 3 + (-328) * x ^ 4) * a0 +
      (159 * x ^ 0 + (-69) * x ^ 1 + (-64) * x ^ 2 + 21 * x ^ 3 + (-211) * x ^ 4 + (-64) * x ^ 5) * a1 +
      (7 * x ^ 0 + (-46) * x ^ 1 + 62 * x ^ 2 + 23 * x ^ 3 + 14 * x ^ 4 + 30 * x ^ 5 + 15 * x ^ 6) * a2
  have b : 4 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
    linear_combination hEqB + ((12 * x ^ 2 + 6 * x + 2) * v - 12 * x ^ 2) * two)
  refine one_ne_zero (α := k) ?_
  linear_combination -e2 - (x ^ 2 - x) * b + (v + 1 + 2 * x ^ 5) * two

theorem squarefree_of_squarefree_map {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F] {a : R[X]}
    (hm : a.Monic) (h : Squarefree (a.map (algebraMap R F))) : Squarefree a := by
  intro p hp
  have h1 := natDegree_eq_zero_of_isUnit (h (p.map (algebraMap R F)) (by
    rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hp))
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective R F)] at h1
  have h2 := hm.isUnit_leadingCoeff_of_dvd ((dvd_mul_right p p).trans hp)
  rw [eq_C_of_natDegree_eq_zero h1, isUnit_C]
  rwa [leadingCoeff, h1] at h2

end Surfaces

open Surfaces in
theorem global_model_exists (point_bound_inputs : GaloisBasis) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists) : GlobalModel2 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := octic_hyperelliptic_model_exists hb _ poly_squarefree_rat (poly_monic_natDegree_eight ℚ).2
  have : CharZero K := algebraRat.charZero K
  have hyNeZero : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have x0 : x ≠ 0 := fun h => hd.1 (h ▸ isAlgebraic_zero)
  have : IsPrincipalIdealRing (𝓞 ℚ) := .of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  have p2 : Prime (2 : (𝓞 ℚ)[X]) := by
    rw [← map_ofNat C, prime_C_iff, ← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_ofNat]
    exact Int.prime_two
  have sq : Squarefree (H (𝓞 ℚ) ^ 2 + 4 * X ^ 4) := squarefree_of_squarefree_map (F := ℚ) (poly_monic_natDegree_eight _).1 (by
    simpa only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
      map_X] using poly_squarefree_rat)
  have e := hd.2.2.1
  simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] at e
  obtain ⟨C, 𝒳, f, i, ⟨ε⟩, hS⟩ := exists_stable_model_of_nodal_closures (O := 𝓞 ℚ) point_bound_inputs hb point_bound_inputs.cramer hK hd.1 hyNeZero
    (nodal_closure_of_squarefree_discriminant hj p2 hd.1 hd.2.1 (by simpa only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] using e)
      hd.2.2.2 sq (poly_monic_natDegree_eight _).1 (cyclotomic_pair_admissible _))
    (nodal_closure_of_squarefree_discriminant hj p2 hdr.1 hdr.2.1 (by
      simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      rw [div_pow, e]
      field_simp
      ring) hdr.2.2.2 sq (poly_monic_natDegree_eight _).1 (cyclotomic_pair_admissible _))
  exact ⟨C, 𝒳, f, i, (Nat.le_succ 2).trans (three_le_genus_of_forms hb C K ε hK _ hli hreg), hS⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
