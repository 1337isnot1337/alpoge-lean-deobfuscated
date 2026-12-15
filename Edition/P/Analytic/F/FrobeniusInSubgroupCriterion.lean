/- Reading edition
For an abelian extension and an unramified prime, shows the Frobenius lies in a subgroup
exactly when the prime is the relative norm of a maximal ideal of the fixed field.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.F.FrobeniusRestrictionToFixedField
import P.Analytic.F.FrobeniusUnderTowersAndRootsOfUnity

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem frobenius_mem_iff_degree_one_prime {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (hUnramified2 : ¬ isRamifiedPrime K M p) :
    arithmeticFrobeniusOrOne K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with hFDef
  constructor
  · intro hF
    obtain ⟨P', hLiftMaximal, hLiftLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := frobenius_fixedField_restrict hab D hp hUnramified2 hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, hPMaximal, hRelNormEq⟩
    have hPUnderEq : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← hRelNormEq]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have hPUnderNeTop : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le hPUnderNeTop hle).symm
    have : P.LiesOver p := ⟨hPUnderEq.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [hRelNormEq] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have hTwoLeAbsNorm : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective hTwoLeAbsNorm (by simpa using h2.symm))
    obtain ⟨Q, hQMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have hQUnderEq : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, hPUnderEq]
    have : Q.IsPrime := hQMaximal.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := isArithFrob_frobenius hab hp hUnramified2 Q hQUnderEq
    have hmem := frob_mul_inv_pow_mem_inertia Q σ hσ (arithmeticFrobeniusOrOne K M p) hτ
    rw [hQP, hf, pow_one, inertia_eq_bot_of_unramified hUnramified2 Q hQUnderEq, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← hFDef,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end RayNormReciprocity

end Deduction2
