/- Reading edition
Bounds minimal polynomial degrees through finite field towers and combines specialization
estimates to obtain a common number field and height bounds for bounded elements.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.A.AbsoluteHeightArithmeticBounds
import P.AdditionalResults.V.ValuationResiduesAndRootLifting
set_option autoImplicit false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Module (finrank)
open SupportingFramework (affineHeight3)
open SupplementaryConsequences (Le boostedConfig le_tower3 le_T_of_le_T T_comp_le)
open SupplementaryConsequences.B.Z (bounded_coeff_optionEquiv exceptional_mono3 eval_optionEquivLeft_eq_aeval2)
open Fintype (card)
open scoped Classical
noncomputable section
namespace ImportedFramework.K

namespace AdditionalConditions
theorem minpoly_degree_le_finrank_mul_degree (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem degree_le3 {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  minpoly_degree_le_finrank_mul_degree k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → Qbar} {H : MvPolynomial (Option τ) ℤ}
theorem bounded_optionEquivLeft (hb : Bounded2 g H) : BoundedPolynomial g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, bounded_coeff_optionEquiv hb⟩
theorem nz (hw : ¬ Exceptional2 g w) (h0 : H ≠ 0) (hb : Bounded2 g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] Qbar).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), bounded_coeff_optionEquiv hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] Qbar).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem left_independent_input_proof [Fintype τ] (hw : ¬ Exceptional2 g w) (c : card τ ≤ g) :
    ∃ s : Finset Qbar, s.card ≤ SupplementaryConsequences.T 12 g ∧ ∀ a, a ∈ s ↔ AlgOfSize2 g w a := by
  have c0 := SupplementaryConsequences.B.BoundedPolynomials2.boundedPolyCount_bound2 (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ SupplementaryConsequences.T 2 g := boostedConfig 2 0 ((Le.pairSub (le_tower3 0 le_rfl)).add ((Le.pairSub (le_tower3 0 c)).add Le.discriminant_estimates_le_bound))
  have t : SupplementaryConsequences.T 8 (g + (card τ + 1)) ≤ SupplementaryConsequences.T 11 g := le_T_of_le_T (T_comp_le t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] Qbar).toRingHom).roots.toFinset).filter (AlgOfSize2 g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (boostedConfig 1 11 ((Le.pairSub (c0.trans t)).mul (Le.pairSub (le_tower3 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (bounded_optionEquivLeft (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (eval_optionEquivLeft_eq_aeval2 a w H).trans he
theorem indexWeight (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] (hw : ¬ Exceptional2 g w) (m : ∀ t, w t ∈ F) {a : Qbar}
    (h : AlgOfSize2 g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F Qbar).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] Qbar).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F Qbar (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (degree_le3 F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (bounded_optionEquivLeft hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (eval_optionEquivLeft_eq_aeval2 a w H).trans he
theorem isPlaneNorm_of_finrank_height_le (F : IntermediateField ℚ Qbar) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ SupplementaryConsequences.T 12 g) {a : Qbar} (u : a ∈ F)
    (h : affineHeight3 a ≤ g) : IsExceptionalNumber (SupplementaryConsequences.T 20 g) a := by
  haveI binaryEquiv : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, affineHeight3 x.1 = Height.logHeight₁ x / finrank ℚ F := SupportingFramework.SupportingConditions.absHeight_eq_logHeight_div_finrank ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F Qbar).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := AuxiliaryBoundConditions.eq_of_comp_equiv_symm_eq (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact exceptional_mono3 (AuxiliaryBoundConditions.bounded_number_of_size ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (boostedConfig 1 19 ((Le.pairSub le_rfl).add Le.discriminant_estimates_le_bound))
end AdditionalConditions
open AdditionalConditions
theorem degree_and_height_companion : BoundedSizeFieldAndHeight := by
  have i : ∀ a : Qbar, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (isPlaneNorm_of_finrank_height_le ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (le_tower3 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (tower_le_U_succ (le_U 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨binaryEquiv, r, -⟩ := (BoundConditions.discriminant_estimates_le_bound g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (exceptionalField g) := binaryEquiv.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨exceptionalField g, fd⟩, r.trans (tower_le_U_succ (le_U 1 g)), fun a h => absurd h.1 c⟩
  have hgLeG : g ≤ G := (le_U 1 g).trans hG
  have hw : ¬ Exceptional2 g fun t => M.val (M.y t) := fun h => M.gen (exceptional_mono3 h hgLeG)
  obtain ⟨s, sc, hs⟩ := left_independent_input_proof hw c
  have V := BoundConditions.ValuationModel.val Ω τ G M
  have key : ∀ a, BoundedAlgebraicPresentation M.y g a → AlgOfSize2 g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a hgLeG h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ SupplementaryConsequences.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (indexWeight (exceptionalField g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (SupplementaryConsequences.T 15 g * g) ^ s.card ≤ SupplementaryConsequences.T 18 g :=
    boostedConfig 3 15 (((Le.pairSub le_rfl).mul (Le.pairSub (le_tower3 15 le_rfl))).pow (Le.pairSub (le_T_of_le_T sc)))
  have t2 : 2 * g + 2 ≤ SupplementaryConsequences.T 2 g := boostedConfig 2 0 ((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (le_tower3 0 le_rfl))).add Le.discriminant_estimates_le_bound)
  have hTwoGLeU : 2 * g + 2 ≤ U 1 g := t2.trans (tower_le_U_succ (le_U 0 g))
  refine ⟨⟨adjoin ℚ (s : Set Qbar), finiteDimensional_adjoin fun z _ => i z⟩,
    ((AuxiliaryBoundConditions.degree_bound_of_annihilating_polynomials s q).trans t).trans (tower_le_U_succ (le_U 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((BoundConditions.height_arithmetic_and_evaluation_bounds.2 τ g fun t => M.val (M.y t)).2 _ _ (bounded_optionEquivLeft hb) (nz hw h0 hb) ((eval_optionEquivLeft_eq_aeval2 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hTwoGLeU) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (BoundConditions.height_arithmetic_and_evaluation_bounds.1 _ 0).1) zero_le_one
end ImportedFramework.K
