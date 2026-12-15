/- Reading edition
Shows algebraically independent families in a prime quotient of a polynomial ring have
size at most its dimension, and that adjoining one element drops dimension by at most one.
-/

import P.PureShimura.H.HomogeneousPolynomialFunctionCounts
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.HodgeDecomposition
open MvPolynomial
open Siegel2.F (transcendenceRank2 indepModIdeal)

theorem indicator2 {κ : Type} {P : Ideal (MvPolynomial κ ℂ)} {r : ℕ} {j : Fin r → κ} :
    indepModIdeal P j ↔ AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (X (j i)) :=
  (algebraicIndependent_iff.trans (forall_congr' fun R => by
    rw [← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, rename_eq_aeval]; rfl)).symm
theorem algebraic_independent_card_le_dim {κ : Type} [Fintype κ] {P : Ideal (MvPolynomial κ ℂ)} (h : P.IsPrime) {n : ℕ} {x : Fin n → MvPolynomial κ ℂ ⧸ P}
    (hx : AlgebraicIndependent ℂ x) : n ≤ transcendenceRank2 P := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mkₐ ℂ P ∘ X))) (MvPolynomial κ ℂ ⧸ P) := ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, by
      rw [Algebra.adjoin_range_eq_range_aeval, ← aeval_unique]; exact Ideal.Quotient.mkₐ_surjective ℂ P a⟩ : Algebra.adjoin ℂ _)⟩
  have := (faithfulSMul_iff_algebraMap_injective ℂ _).2 (algebraMap ℂ (MvPolynomial κ ℂ ⧸ P)).injective
  obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range (Ideal.Quotient.mkₐ ℂ P ∘ X))
  obtain ⟨m, f, f1, rfl⟩ := ((Set.finite_range _).subset t1).fin_param
  choose j hj using Set.range_subset_iff.1 t1
  have l := hx.cardinalMk_le_trdeg.trans_eq (t2.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_range_eq f f1))
  rw [Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le] at l
  refine l.trans (((Siegel2.F.prime_ideal_trdeg_properties Siegel2.F.generic_extension_of_finite_type κ P h).1 m).2 ⟨j, indicator2.2 ?_⟩)
  rw [show (fun i => Ideal.Quotient.mkₐ ℂ P (X (j i))) = f from funext hj]
  exact (algebraicIndependent_subtype_range f1).1 t2.1
theorem dim_le_succ_of_minimal_prime_over_span : KrullDimensionHyperplane := fun κ _ P Q f hP hQ => by
  classical
  have q := hQ.isPrime
  have l : P ≤ Q := le_sup_left.trans hQ.le
  have ht := Ideal.map_height_le_one_of_mem_minimalPrimes hQ
  have e : Q.map (Ideal.Quotient.mk P) = RingHom.ker (Ideal.Quotient.factorₐ ℂ l) := .trans (by rw [Ideal.mk_ker])
    (Ideal.ker_quotient_lift (Ideal.Quotient.mk Q) (l.trans_eq Ideal.mk_ker.symm)).symm
  rw [e] at ht
  have := RingHom.ker_isPrime (Ideal.Quotient.factorₐ ℂ l)
  obtain ⟨s, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial κ ℂ ⧸ P)
  obtain ⟨j, hj⟩ := ((Siegel2.F.prime_ideal_trdeg_properties Siegel2.F.generic_extension_of_finite_type κ P hP).1 _).1 le_rfl
  refine (algebraicIndependent_of_aeval (y := g ∘ X) (indicator2.1 hj) fun i => by rw [← aeval_unique]; exact g2 _).trans ?_
  obtain _ | s := s
  · exact Nat.zero_le _
  let _ := g.toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 (show Function.Injective (algebraMap _ _) from g1)
  have : Algebra.IsIntegral (MvPolynomial (Fin (s + 1)) ℂ) (MvPolynomial κ ℂ ⧸ P) := ⟨g2⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (s + 1), indepModIdeal ((RingHom.ker (Ideal.Quotient.factorₐ ℂ l)).under _) i.succAbove := by
    generalize RingHom.ker (Ideal.Quotient.factorₐ ℂ l) = J at *
    by_cases z : J.under (MvPolynomial (Fin (s + 1)) ℂ) = ⊥
    · exact ⟨0, fun R m => (map_eq_zero_iff _ (rename_injective _ Fin.succAbove_right_injective)).1 (z.le m)⟩
    obtain ⟨π, m, p⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance z
    have := (Ideal.span_singleton_prime p.ne_zero).2 p
    obtain ⟨J', a, b, c⟩ := Ideal.exists_ideal_le_liesOver_of_le J ((Ideal.span_singleton_le_iff_mem _).2 m)
    obtain rfl : J' = J := a.eq_of_not_lt fun u => p.ne_zero ((map_eq_zero_iff g g1).1 ((Ideal.height_eq_zero_iff_eq_bot.1
      (ENat.lt_one_iff_eq_zero.1 ((Ideal.height_le_iff (n := 1)).1 ht J' b u))).le
        (show g π ∈ J' from c.over.le (Ideal.mem_span_singleton_self π))))
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 fun u : π.vars = ∅ => p.not_isUnit (by
      rw [vars_eq_empty_iff_eq_C.1 u] at p ⊢
      exact (IsUnit.mk0 _ (C_ne_zero.1 p.ne_zero)).map C)
    refine ⟨i, fun R u => (map_eq_zero_iff _ (rename_injective _ (Fin.succAbove_right_injective (p := i)))).1 (by_contra fun n => ?_)⟩
    obtain ⟨v, hvEq⟩ := Ideal.mem_span_singleton.1 (c.over.ge u)
    refine (mem_vars_rename i.succAbove R (j := i) ?_).elim fun a b => i.succAbove_ne a b.2
    rw [vars_def, Multiset.mem_toFinset] at hi ⊢
    rw [hvEq, degrees_mul_eq p.ne_zero (right_ne_zero_of_mul (hvEq ▸ n))]
    exact Multiset.mem_add.2 (.inl hi)
  refine Nat.succ_le_succ (algebraic_independent_card_le_dim q (x := fun a => (Ideal.Quotient.factorₐ ℂ l).comp g (X (i.succAbove a)))
    (algebraicIndependent_iff.2 fun R z => hi R ?_))
  rw [← comp_aeval_apply] at z
  rw [rename_eq_aeval]
  exact z

end PureShimura2.GeometricPointStabilizers.HodgeDecomposition
