/- Reading edition
Characterizes bounded algebraic numbers by integer annihilating polynomials and combines
counting, height, degree, and discriminant estimates to establish numerical bounds.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.I.IntegerPolynomialRootAndFieldBounds
import P.AdditionalResults.A.AbsoluteLogHeightBasics
import P.AdditionalResults.C.CountingBoundedIntegerPolynomials
import P.AdditionalResults.B.BoundedPolynomialExceptionalSets
set_option autoImplicit false
noncomputable section
namespace BoundConditions.AuxiliaryBoundConditions
open Polynomial NumberField Height Module IntermediateField
open SupportingFramework (AlgNumbers affineHeight3)
open SupplementaryConsequences (T Le boostedConfig le_tower3 le_T_of_le_T)
variable {g : ℕ} {a : AlgNumbers}
theorem bounded_number_iff_exists_polynomial : IsExceptionalNumber g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ coeffNatAbsSum6 p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), total_degree_le_iff_nat_degree_le.1 b.1, coeff_abs_sum_eq_of_univariate.symm.trans_le b.2, (aeval_of_univariate _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨map26 p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨total_degree_le_iff_nat_degree_le.2 b, coeff_abs_sum_eq_of_univariate.trans_le c⟩, (aeval_of_univariate _).trans d⟩⟩
theorem bounded_number_of_size (h : Size2 g a) : IsExceptionalNumber (g + 2) a := let ⟨p, u, b, c, d⟩ := h; bounded_number_iff_exists_polynomial.2 ⟨p, u, by omega, coeff_nat_abs_sum_le_two_pow b c, d⟩
theorem left_independent_input_proof (g : ℕ) : ∃ s : Finset AlgNumbers, {a | IsExceptionalNumber g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := SupplementaryConsequences.B.BoundedPolynomials2.boundedPolyCount_bound2 Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (SupplementaryConsequences.tower_mono_base 8 ((Nat.add_right_comm _ _ _).trans_le (SupplementaryConsequences.base_add_height_le_tower 1 _))).trans_eq (SupplementaryConsequences.slotDegree_comp 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots AlgNumbers).toFinset).filter (IsExceptionalNumber g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (boostedConfig 1 9 ((Le.pairSub (c.trans t)).mul (Le.pairSub (le_tower3 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := bounded_number_iff_exists_polynomial.1 h
    refine Finset.mem_biUnion.2 ⟨map26 p, f.mem_toFinset.2 ⟨total_degree_le_iff_nat_degree_le.2 b, coeff_abs_sum_eq_of_univariate.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (total_degree_le_iff_nat_degree_le.1 (f.mem_toFinset.1 m).1)))
theorem copyIndex {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem eq_of_comp_equiv_symm_eq {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have hNe3 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.discriminant_estimates_le_bound ((Le.pairSub (le_tower3 12 le_rfl)).mul (Le.pairSub r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b hNe3 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := PureShimuraBounds2.K.AuxiliaryGaloisFields.squareZeroMap i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((copyIndex x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (le_T_of_le_T r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (boostedConfig 7 12 ?_))
  exact ((hNe3.mul hNe3).pow (Le.pairSub r)).mul (((Le.pairSub r).pow (Le.pairSub r)).mul (hNe3.pow (Le.pairSub ((u.trans d).trans r))))
end BoundConditions.AuxiliaryBoundConditions
namespace BoundConditions
open AuxiliaryBoundConditions Polynomial Module IntermediateField
open SupportingFramework (AlgNumbers affineHeight3)
open SupplementaryConsequences (T Le boostedConfig le_tower3 le_T_of_le_T)
theorem discriminant_estimates_le_bound : ExceptionalNumberAndFieldBounds := fun g => by
  obtain ⟨s, e, c⟩ := left_independent_input_proof g
  choose! P p0 p1 p2 dyadic_theta_dependence_of_components using fun a (h : IsExceptionalNumber g a) => bounded_number_iff_exists_polynomial.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (dyadic_theta_dependence_of_components z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (exceptionalField g) := by
    rw [exceptionalField, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (exceptionalField g) ≤ T 12 g := by
    rw [exceptionalField, e]
    exact (AuxiliaryBoundConditions.degree_bound_of_annihilating_polynomials s q).trans (boostedConfig 2 10 ((Le.pairSub (le_tower3 10 le_rfl)).pow (Le.pairSub c)))
  haveI binaryEquiv : NumberField (exceptionalField g) := { to_finiteDimensional := fd }
  have hq : ∀ x : exceptionalField g, affineHeight3 x.1 = Height.logHeight₁ x / finrank ℚ (exceptionalField g) := SupportingFramework.SupportingConditions.absHeight_eq_logHeight_div_finrank ⟨exceptionalField g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (exceptionalField g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (exceptionalField g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (exceptionalField g) AlgNumbers).toIntAlgHom
  have m : ∀ a, IsExceptionalNumber g a → a ∈ (exceptionalField g) := fun a h => subset_adjoin ℚ {a | IsExceptionalNumber g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (exceptionalField g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (dyadic_theta_dependence_of_components a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => bounded_number_of_size, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    binaryEquiv, le_T_of_le_T r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := eq_of_comp_equiv_symm_eq (K := (exceptionalField g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact SupplementaryConsequences.B.Z.exceptional_mono3 (bounded_number_of_size ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (boostedConfig 1 19 ((Le.pairSub le_rfl).add Le.discriminant_estimates_le_bound))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact SupplementaryConsequences.B.Z.bounded_X7 _
    · exact SupplementaryConsequences.B.Z.bounded_sub6 (SupplementaryConsequences.B.Z.bounded_mono183 (SupplementaryConsequences.B.Z.bounded_X7 _)) (SupplementaryConsequences.B.Z.bounded_C3 (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (exceptionalField g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, IsExceptionalNumber g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (discr_bound_of_separating_integral_family (K := (exceptionalField g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (exceptionalField g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (SupplementaryConsequences.large_T 12 g)) (le_T_of_le_T c)
      (boostedConfig 2 0 (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub (le_tower3 0 le_rfl)))) r).trans (boostedConfig 4 12 (Le.pow Le.discriminant_estimates_le_bound ((Le.pairSub le_rfl).pow Le.discriminant_estimates_le_bound)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end BoundConditions
