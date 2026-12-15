/- Reading edition
Shows a cyclic unramified extension of a totally complex field is trivial when Frobenius
is trivial on a set of primes supporting ideal representatives, via norms from the
extension.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.C.CyclicRayNormQuotientLowerBound
import P.Analytic.S.SplitPrimesAndTrivialRayQuotient

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem exists_norm_preimage_of_supported [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p)
    (S : Finset (Ideal (𝓞 K)))
    (hFrobeniusEqOne : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hPMaximal : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p hPMaximal Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := RayNormReciprocity.exists_prime_norm_of_trivial_frob hab hPMaximal (hUnramified2 p hPMaximal)
      (hFrobeniusEqOne p hpS)
    obtain ⟨idealWitness, hIdealWitness, hABound⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * idealWitness, mul_ne_zero hP0 hIdealWitness, ?_⟩
    rw [map_mul, hP, hABound]

theorem finrank_eq_one_of_unramified_of_frob_eq_one [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hPrimeSet : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S)) (hFrobeniusEqOne : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, hModulusSpec, hle⟩ := RayNormReciprocity.cyclic_ray_norm_lower_bound K L hcyc
  have hmZeroTop : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact hUnramified2 p hp ((hModulusSpec p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq hmZeroTop.symm)
  have hNonzeroTopCondition : ∀ a : 𝓞 K, a ≠ 0 → RayNormReciprocity.satisfiesRayCondition K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : RayNormReciprocity.rayNormQuotientCard K L ⊤ ≤ 1 := by
    unfold RayNormReciprocity.rayNormQuotientCard
    have key : ∀ I : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤, RayNormReciprocity.rayNormRelation K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, hIdealCondition, heq, hsupp⟩ := hPrimeSet I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := exists_norm_preimage_of_supported hcyc hUnramified2 S hFrobeniusEqOne J hIdealCondition hsupp
      refine ⟨a, b, ⊤, B, hNonzeroTopCondition a ha, hNonzeroTopCondition b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end Deduction2.ZetaDivisibility.CoverStatement
