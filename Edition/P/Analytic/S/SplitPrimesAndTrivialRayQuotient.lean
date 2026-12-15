/- Reading edition
Shows that if every prime coprime to m is a relative norm of a coprime ideal, then the ray
norm quotient has at most one class, and unramified primes with trivial Frobenius are
norms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.A.AbelianFrobeniusCharacterization

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem one_satisfiesRayCondition (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K)) : satisfiesRayCondition K F m 1 :=
  ⟨one_ne_zero, by simp, fun v _ => by simp⟩

private theorem coprime_ideal_norm_of_prime_norms {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p)
    (I : Ideal (𝓞 K)) : I ≠ ⊥ → IsCoprime I m → ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧
      IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) A = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd Ideal.zero_eq_bot h0
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨⊤, top_ne_bot, ?_, Ideal.relNorm_top (𝓞 K)⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  | h₃ a p ha hp ih =>
    intro hNonzero hcop
    have hp0 : p ≠ ⊥ := fun e => hNonzero (by rw [e, Ideal.bot_mul])
    have ha0 : a ≠ ⊥ := fun e => hNonzero (by rw [e, Ideal.mul_bot])
    have hCoprimePM : IsCoprime p m := hcop.of_mul_left_left
    have ham : IsCoprime a m := hcop.of_mul_left_right
    have hPMaximal : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
    obtain ⟨P, hP0, hPc, hPn⟩ := h p hPMaximal hCoprimePM
    obtain ⟨A, hANe, hACoprime, hAn⟩ := ih ha0 ham
    refine ⟨P * A, fun e => (Ideal.mul_eq_bot.mp e).elim hP0 hANe, hPc.mul_left hACoprime, ?_⟩
    rw [map_mul, hPn, hAn]

theorem rayNormQuotientCard_le_one_of_prime_norms {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p) :
    rayNormQuotientCard K F m ≤ 1 := by
  have htop : IsCoprime (⊤ : Ideal (𝓞 F)) (m.map (algebraMap (𝓞 K) (𝓞 F))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hTopCoprime : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  let T : CoprimeNonzeroIdeal K m := ⟨⊤, top_ne_bot, hTopCoprime⟩
  have key : ∀ I : CoprimeNonzeroIdeal K m,
      Quot.mk (fun I J : CoprimeNonzeroIdeal K m => rayNormRelation K F m I.1 J.1) I = Quot.mk _ T := by
    intro I
    apply Quot.sound
    obtain ⟨A, hANe, hACoprime, hAn⟩ := coprime_ideal_norm_of_prime_norms m h I.1 I.2.1 I.2.2
    refine ⟨1, 1, ⊤, A, one_satisfiesRayCondition K F m, one_satisfiesRayCondition K F m, top_ne_bot, hANe, htop,
      hACoprime, ?_⟩
    simp [Ideal.relNorm_top (𝓞 K), hAn, T]
  have hsub : Subsingleton (Quot fun I J : CoprimeNonzeroIdeal K m => rayNormRelation K F m I.1 J.1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => exact (key a).trans (key b).symm
  have : Finite (Quot fun I J : CoprimeNonzeroIdeal K m => rayNormRelation K F m I.1 J.1) := Finite.of_subsingleton
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem exists_prime_norm_of_trivial_frob {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (hab : ∀ a b : Gal(F/K), a * b = b * a)
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (hUnramified2 : ¬ isRamifiedPrime K F p) (h1 : arithmeticFrobeniusOrOne K F p = 1) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.under (𝓞 K) = p ∧ Ideal.relNorm (𝓞 K) P = p := by
  obtain ⟨Q, hQMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p
  have hQUnderEqP : Q.under (𝓞 K) = p := hQLiesOver.1.symm
  have := hQMaximal
  have := hQLiesOver
  have := hp
  have hfr := isArithFrob_frobenius hab hp hUnramified2 Q hQUnderEqP
  rw [h1] at hfr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hfr
  have hx : ∀ x : 𝓞 F ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hfr y
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hy
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hy
  rw [hQUnderEqP] at hx hfin
  set q := Nat.card (𝓞 K ⧸ p) with hq
  have hPNeTop : p ≠ ⊤ := hp.ne_top
  have hOneLtQ : 1 < q := Finite.one_lt_card
  let : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ Q) := Module.finite_of_finite (𝓞 K ⧸ p)
  let : Fintype (𝓞 F ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 F ⧸ Q) ≤ q := by
    have hNonzero := FiniteField.X_pow_card_sub_X_ne_zero (K' := 𝓞 F ⧸ Q) hOneLtQ
    have hsub : (Finset.univ : Finset (𝓞 F ⧸ Q)).val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ Q)).roots := by
      intro a _
      rw [Polynomial.mem_roots hNonzero]
      simp [hx a]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hOneLtQ, Finset.card_univ] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  have hQPowInertiaEqCard : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 F ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg p Q (R := 𝓞 K)
    simpa [Submodule.cardQuot_apply, hq] using this
  have hf : Q.inertiaDeg (𝓞 K) = 1 := by
    have hpos := Ideal.inertiaDeg_pos Q (𝓞 K)
    by_contra hNonzero
    have h2 : 2 ≤ Q.inertiaDeg (𝓞 K) := by omega
    have : q ^ 2 ≤ q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) h2
    have : q < q ^ 2 := by nlinarith
    omega
  refine ⟨Q, hQMaximal, hQUnderEqP, ?_⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal Q p, hf, pow_one]

end

end RayNormReciprocity

end Deduction2
