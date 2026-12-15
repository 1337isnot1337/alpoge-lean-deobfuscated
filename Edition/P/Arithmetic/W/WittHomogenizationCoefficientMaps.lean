/- Reading edition
Shows that weighted homogenization commutes with coefficient maps and applies the Witt
lift invariant to identify the first two Witt coefficients.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WeightedHomogeneousWittLiftInvariant

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial

namespace MapsIntegerSteps

theorem sum_map_eq_sum_comp {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem map_weightedHomogenize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (weightedHomogenize a N G) = weightedHomogenize a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [weightedHomogenize, sum_map_eq_sum_comp, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem weighted_homogenize_is_weighted_homogeneous {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) :
    (weightedHomogenize a N G).IsWeightedHomogeneous (homogenizationWeights a N) (2 * N * (a * N)) := by
  unfold weightedHomogenize
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have upperScaleNN : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel upperScaleNN]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (homogenizationWeights a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (homogenizationWeights a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (homogenizationWeights a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (homogenizationWeights a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have w0 : homogenizationWeights a N 0 = 2 * N := rfl
  have hWidthBound : homogenizationWeights a N 1 = 2 * N * a := rfl
  have two_mul_dist_le_of_geodesics : homogenizationWeights a N 2 = 1 := rfl
  rw [w0, hWidthBound, two_mul_dist_le_of_geodesics, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end MapsIntegerSteps

theorem maps_integer_steps : MapsIntegerSteps := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    MapsIntegerSteps.wittLiftInvariant_of_homogeneous (p := p) (K := K) (MapsIntegerSteps.weighted_homogenize_is_weighted_homogeneous hG)
  rw [MapsIntegerSteps.map_weightedHomogenize] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end ArithmeticCore.EffectiveDiophantineBounds
