/- Reading edition
Shows every finite-dimensional subfield of ℂ over ℚ lies inside the splitting field of
some rational polynomial, then uses this Galois number field to assemble the prime
matching statement.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Polynomial NumberField

def polyRootField (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance instIsSplittingFieldPolyRootField (P : ℚ[X]) : IsSplittingField ℚ (polyRootField P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance instFiniteDimensionalPolyRootField (P : ℚ[X]) : FiniteDimensional ℚ (polyRootField P) :=
  IsSplittingField.finiteDimensional _ P

instance instNormalPolyRootField (P : ℚ[X]) : Normal ℚ (polyRootField P) := Normal.of_isSplittingField P

instance instIsGaloisPolyRootField (P : ℚ[X]) : IsGalois ℚ (polyRootField P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance instNumberFieldPolyRootField (P : ℚ[X]) : NumberField (polyRootField P) := {}

theorem exists_poly_rootField_contains (L : E.ComplexSubfield) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ polyRootField P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ polyRootField P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem prime_matching_from_hypotheses : PrimeMatchingFromHypotheses := by
  intro hConstantExists hAuxInput L σ r hfd hr
  obtain ⟨c, hc⟩ := hConstantExists
  obtain ⟨P, hle⟩ := exists_poly_rootField_contains L
  set L' := polyRootField P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have hRrPos : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, hFrob, -⟩ := hc ℚ L' σ' rr hRrPos
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, hv, hPlaceSpec, -⟩ := hAuxInput ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm hFrob
  refine ⟨p, v, hv, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := hPlaceSpec ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end PureShimura2.E7
