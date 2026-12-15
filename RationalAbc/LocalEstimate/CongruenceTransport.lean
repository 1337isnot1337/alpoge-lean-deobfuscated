import RationalAbc.LocalEstimate.CongruenceCoefficients
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transporting the coefficient bound to a prime

Project 11, P.M66005:10–40,82–89. Start with the rational coefficient
bound at slope k−2. Antitonicity gives the bound at slope k needed for
the divisibility argument. The translation matrix is upper triangular
with diagonal entries one. Thus one can return from the translated
coordinates over ℚ and reduce the integral change of basis.

The rational coefficient bound and compatibility of the reduction
with coordinate products and unimodular matrices are explicit inputs.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.SubmoduleModel PrimeGeometry.Estimates
open Preliminary.Exchange.ProjectiveInterpolation Polynomial
namespace PrimeCosts
namespace Congruence

theorem translate_det (n e : ℕ) : (translate n e).det = 1 := by
  have tri : (translate n e).IsUpperTriangular := by
    intro i j h
    have lt : (j : ℕ) < i := h
    rw [translate, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt lt, Nat.cast_zero, mul_zero]
  rw [Matrix.det_of_isUpperTriangular tri]
  simp only [translate, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Finset.prod_const_one]

private theorem recover {M : SubmoduleModel.{0} ℚ} {e : ℕ} (X : M.Sub (Fin e))
    (g : Matrix (Fin e) (Fin e) ℚ) (hg : IsUnit g.det) : (X.comap2 g).map g = X := by
  rw [← Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hg) (Matrix.mul_nonsing_inv _ hg),
    Sub.map_map, Matrix.mul_nonsing_inv _ hg, Sub.map_one2]

/-- The two reduction rules used here are the forward inclusions in
P.M50779:71–86 for coordinate products and changes of basis over ℤ. -/
structure Reduction (N : ValuedSpace.{0} ℚ) (M : SubmoduleModel.{0} ℤ) where
  lower : ∀ e, N.Sub (Fin e) →o M.Sub (Fin e)
  single : N.Sub Unit →o M.Sub Unit
  box : ∀ {e} (V : Fin e → N.Sub Unit),
    lower e (JetSteps.productSpace (M := N) V) ≤ coefficientBox (M := M) (single ∘ V)
  split : ∀ {e} (g : Matrix (Fin e) (Fin e) ℤ), IsUnit g.det → ∀ X : N.Sub (Fin e),
    lower e (X.map (g.map (Int.castRingHom ℚ))) ≤ (lower e X).map g

/-- P.M90125:160–162 via P.M66005:23–30. To use this for
`Coefficients.translated`, take a = R−j, identify the reduced X with
`words j` and the reduced steps with the local cuts for F n. -/
theorem Reduction.translated_bound {N : ValuedSpace.{0} ℚ} {M : SubmoduleModel.{0} ℤ}
    (D : Reduction N M) (n j k : ℕ) (a : ℝ)
    (X : N.Sub (Fin (j + 1))) (step : ℝ → N.Sub Unit) (anti : Antitone step)
    (jet : X.comap2 (JetSteps.changeMatrix !![1, (n : ℚ); 0, 1] (j + 1)) ≤
      JetSteps.productSpace (M := N) fun i : Fin (j + 1) =>
        step (a - (i : ℕ) * (k - 2 : ℝ))) :
    D.lower (j + 1) X ≤
      (coefficientBox (M := M) fun i : Fin (j + 1) => D.single (step (a - (i : ℕ) * k))).map
        (translate n (j + 1)) := by
  let g := translate n (j + 1)
  let gq := g.map (Int.castRingHom ℚ)
  have unit : IsUnit g.det := by rw [show g.det = 1 from translate_det n (j + 1)]; exact isUnit_one
  have castUnit : IsUnit gq.det := by
    change IsUnit (((Int.castRingHom ℚ).mapMatrix g).det)
    rw [← RingHom.map_det]
    exact unit.map (Int.castRingHom ℚ)
  have bound : X.comap2 gq ≤ JetSteps.productSpace (M := N) fun i : Fin (j + 1) =>
      step (a - (i : ℕ) * k) := by
    rw [show gq = _ from translate_cast n (j + 1)]
    refine jet.trans (iInf_mono fun i => Sub.comap_mono2 _ (anti ?_))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) _
  have drop := (D.lower (j + 1)).monotone bound
  have first := D.split g unit (X.comap2 gq)
  change D.lower (j + 1) ((X.comap2 gq).map gq) ≤ _ at first
  rw [recover X gq castUnit] at first
  exact first.trans (Sub.map_mono2 _ (drop.trans (D.box _)))

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
