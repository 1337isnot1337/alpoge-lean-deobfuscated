/- Reading edition
Proves compatibility of finite Legendre subgroup data with field embeddings and bounds the
absolute degree of the two-torsion splitting field by six times the base degree.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LegendreArithmeticReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.ArithmeticReductions

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G Polynomial WeierstrassCurve.Affine

theorem extended_subgroup_data_map : ExtendedSubgroupMapCompatibility := by
  intro SampleDomain TargetField _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, xc (m P) = φ (xc P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have hLevelSet : nonzeroSubgroupPoints (φ l) (C.map m) = m '' nonzeroSubgroupPoints l C := by
    have h0 : nonzeroSubgroupPoints (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (nonzeroSubgroupPoints l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : SampleDomain → SampleDomain) (g' : TargetField → TargetField), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ nonzeroSubgroupPoints (φ l) (C.map m), g' (xc T) = φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (xc T)) := by
    intro g g' hg
    rw [hLevelSet, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (xc T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have hValEq : ord2 (φ l) (C.map m) = ord2 l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have hJointMul : ((ord2 (φ l) (C.map m) : ℕ) : TargetField) = φ (ord2 l C : SampleDomain) := by rw [hValEq, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have haAux6 : alpha_vanishes_on_grade_two (φ l) = φ (alpha_vanishes_on_grade_two l) := by simp [alpha_vanishes_on_grade_two]
  have hsx : hStab2 (φ l) (C.map m) = φ (hStab2 l C) := by
    unfold hStab2; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have htLower : zilber_pink_main (φ l) (C.map m) = φ (zilber_pink_main l C) := by
    unfold zilber_pink_main
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have hSq : special_closure_of_analytic_curve (φ l) (C.map m) = φ (special_closure_of_analytic_curve l C) := by
    unfold special_closure_of_analytic_curve
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨hValEq, ?_, ?_, ?_⟩, hsx, htLower, hSq, by simp [g, htLower, hSq, haAux6, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [isVector_sum_elim]
    · simp [isVector_sum_elim, a, map_ofNat]
    · simp [isVector_sum_elim, P, p, hsx, hJointMul, haAux6, map_ofNat]
    · simp [isVector_sum_elim, Q, htLower, hJointMul, haAux6, map_ofNat]
    · simp [isVector_sum_elim, R, htLower, hSq, hJointMul, haAux6, map_ofNat]
  · unfold Lower2
    rw [hLevelSet, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (xc T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.indicatorWeight
    rw [hLevelSet, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / xc T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem two_torsion_field_degree_le : TwoTorsionFieldDegreeBound := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (PrimeFieldClosure2 W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (PrimeFieldClosure2 W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (PrimeFieldClosure2 W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have h6 : Module.finrank K (PrimeFieldClosure2 W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (PrimeFieldClosure2 W) = Module.finrank ℚ (PrimeFieldClosure2 W) :=
    Module.finrank_mul_finrank ℚ K (PrimeFieldClosure2 W)
  rw [← h7]
  nlinarith



end CyclicIsogenyBounds.F.ArithmeticReductions

namespace CyclicIsogenyBounds.F

theorem extended_subgroup_map_compatibility : ExtendedSubgroupMapCompatibility := ArithmeticReductions.extended_subgroup_data_map

theorem subgroup_data_map_compatibility : SubgroupDataMapCompatibility := fun SampleDomain TargetField _ _ _ _ _ _ φ l m hm C _ =>
  (extended_subgroup_map_compatibility SampleDomain TargetField φ l m hm C).1

theorem two_torsion_field_degree_bound : TwoTorsionFieldDegreeBound := ArithmeticReductions.two_torsion_field_degree_le

end CyclicIsogenyBounds.F
