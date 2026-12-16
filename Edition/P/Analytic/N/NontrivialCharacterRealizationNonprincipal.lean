/- Reading edition
Shows that for an abelian Galois extension, under a character realization hypothesis, the
Hecke character realizing a nontrivial Galois character is not principal.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.Z.ZetaCoefficientDegreeCriterion
import P.Analytic.S.SplittingInDecompositionFixedField
import P.Analytic.S.SplitPrimesMangoldtLowerBound
import P.Analytic.R.RamifiedPrimesDivideDifferent
import P.Analytic.F.FrobeniusAtUnramifiedPrimes

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem realizing_character_not_principal (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {ψ : Gal(L/K) →* ℂˣ} (hψ : ψ ≠ 1) : ¬ (realizingHeckeCharacter hr ψ).IsPrincipalCharacter := by
  classical
  intro hP
  set N : Subgroup Gal(L/K) := ψ.ker with hN
  set M : IntermediateField K L := IntermediateField.fixedField N with hM
  have hfix : M.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hspec := (hr K L ψ).choose_spec.1
  set S : Finset (HeightOneSpectrum (𝓞 K)) := (ramified_primes_finite (K := K) (L := L)).toFinset with hS
  have hsplit : ∀ v ∈ ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ),
      (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal := by
    intro v hWitness
    have hv' : v ∉ fullyRamifiedPrimes K L := fun h => hWitness (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h))
    obtain ⟨Q, hQMaximal2, hQBelow, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
        Q.inertia Gal(L/K) = ⊥ := by
      by_contra hcon
      apply hv'
      show ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥
      intro Q hQMaximal2 hQBelow hI
      exact hcon ⟨Q, hQMaximal2, hQBelow, hI⟩
    have := hQMaximal2
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have hc := hspec Q σ hσ
    have hPsiTrivialOnInertia : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 := by
      intro g hg
      rw [hI] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hPsiTrivialOnInertia), hQBelow] at hc
    have hCharIdealNeZero : (realizingHeckeCharacter hr ψ).toFun v.asIdeal ≠ 0 := by
      change (hr K L ψ).choose.toFun v.asIdeal ≠ 0
      rw [hc]
      exact Units.ne_zero _
    have hcop : IsCoprime v.asIdeal (realizingHeckeCharacter hr ψ).modulus := by
      by_contra h
      exact hCharIdealNeZero (((realizingHeckeCharacter hr ψ).eq_zero_iff v.asIdeal v.ne_bot).mpr h)
    have h1 := hP v.asIdeal v.ne_bot hcop
    have hSigmaMemN : σ ∈ N := by
      rw [hN, MonoidHom.mem_ker]
      apply Units.ext
      change ((ψ σ : ℂˣ) : ℂ) = 1
      rw [← hc]
      exact h1
    have hD : MulAction.stabilizer Gal(L/K) Q ≤ M.fixingSubgroup := by
      rw [stabilizer_eq_zpowers_frobenius hI hσ, hfix]
      exact (Subgroup.zpowers_le).mpr hSigmaMemN
    exact primesOver_card_and_norm_of_decomp_le hab M Q v.asIdeal hQBelow hD
  have hFinrankOne : Module.finrank K M = 1 := by
    apply finrank_eq_one_of_mangoldt_bound K M S
    intro n
    have hsum := finrank_mul_split_mangoldt_le K M ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) hsplit n
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    set f : HeightOneSpectrum (𝓞 K) → ℝ := fun v => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 with hf
    have hfin : (Function.support f).Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
        (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
      intro v hWitness
      rw [Function.mem_support] at hWitness
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
      show Ideal.absNorm v.asIdeal ≤ n
      split_ifs at hk' with h
      · by_cases h0 : Ideal.absNorm v.asIdeal = 0
        · exact absurd (by rw [h0]; simp) hk'
        · rw [← h]
          have hKLower := (Finset.mem_Icc.mp hk).1
          exact le_self_pow (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
      · exact absurd rfl hk'
    show (∑ᶠ v, f v) - ∑ v ∈ S, f v = ∑ᶠ v ∈ (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ, f v
    rw [← finsum_mem_univ, ← finsum_mem_inter_add_sdiff' (t := (S : Set (HeightOneSpectrum (𝓞 K))))
      (by simpa using hfin), Set.univ_inter, finsum_mem_coe_finset, ← Set.compl_eq_univ_sdiff]
    ring
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp hFinrankOne
  have htop : N = ⊤ := by rw [← hfix, hbot, IntermediateField.fixingSubgroup_bot]
  apply hψ
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.one_apply]
  have hg : g ∈ N := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

end

end Chebotarev
end Deduction2
