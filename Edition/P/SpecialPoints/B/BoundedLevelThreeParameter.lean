/- Reading edition
Extracts a parameter satisfying the required level three coordinate conditions with bound
A(20,R) and two auxiliary indices at most R.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H
open PureShimura2 PureShimura2.H Setup6 MvPolynomial EffectiveResidueSeparation
open Siegel2.FrobeniusProjectiveFiltration.Height3 (boundedPoly_mul coeffBound_pow poly_bound_X permutation_expansion_mono)
open scoped IntermediateField

theorem exists_bounded_level_three_parameter : ExistsAlgebraicThetaGenerator := fun D K R hModelPeriods hr cl ⟨hBase, a₀, z₀, m, hm, c, hc, hFinalCond⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, hZetaSpec, -⟩ := PureShimuraBounds2.K.everyAtom.kerFixedField R {z | flagWeightsSatisfy R z} hModelPeriods fun _ h => h
  have m0 : ℚ⟮hBase⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have hRLe : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have hbLe : b ≤ A 1 R := hb.le
  rw [← hb] at hZetaSpec
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, flagWeightsSatisfy R z → Siegel2.FrobeniusProjectiveFiltration.Height3.productCoeff g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : flagWeightsSatisfy R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, hqHeight, hScalars, rfl⟩ := hZetaSpec z h
    have hHeightProps := fun i => (PureShimuraBounds2.K.everyAtom.algebraic_height_properties b _ (PureShimuraBounds2.K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) (hScalars i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (hHeightProps i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨poly_bound_sum_monomials (fun i k => boundedPoly_mul (polynomial_bound_of_small_coeffs ?_)
      (permutation_expansion_mono (coeffBound_pow (poly_bound_X _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hHeightProps i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hqHeight), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, height_bound_mono6 a1 (ack_iterate_mono_index (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (hFinalCond Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      is_galois_of_algebraic_alg_closed := fun σ x x' u e => Λ.is_galois_of_algebraic_alg_closed σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ hBase))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear hZetaSpec a3 a1 a2 m0 hFinalCond hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine permutation_expansion_mono (poly_bound_sum_monomials (X := (R + 1) ^ K.r 3) (fun ν n => boundedPoly_mul (hg _ ((p1 P k').2 ν)).1 (boundedPoly_prod _ fun i _ => permutation_expansion_mono
      (coeffBound_pow (poly_bound_X _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.PowerSeriesHeightBounds.mem_boxFinset_iff.2 (dg ν n)).trans N.PowerSeriesHeightBounds.card_boxFinset_le).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift hModelPeriods (by decide) | with_reducible first | apply Setup6.ad hModelPeriods | apply segmentProfile hModelPeriods | apply scale2 hModelPeriods | apply toPoint2 hModelPeriods
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end PureShimuraBounds2.H
