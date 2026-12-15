/- Reading edition
For an abelian extension generated over L by a primitive Q-th root of unity ζ, shows
Frobenius restricts to Frobenius on L and raises ζ to the norm of the prime.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusUnderTowersAndRootsOfUnity
import P.Analytic.A.AbelianFrobeniusCharacterization

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem frobenius_restrict_and_cyclotomic_action {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (hFixTrivial : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (hUnramified2 : ¬ isRamifiedPrime K L p) (hPMem3 : ¬ isRamifiedPrime K L' p) :
    (arithmeticFrobeniusOrOne K L' p).restrictNormal L = arithmeticFrobeniusOrOne K L p ∧ arithmeticFrobeniusOrOne K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, hPMax, hLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := hLiesOver.over.symm
  have hσ := isArithFrob_frobenius hab' hp hPMem3 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := isArithFrobAt_restrictNormal (F := L) P (arithmeticFrobeniusOrOne K L' p) hσ
    have hUnderEq : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have hUnderSpec := inertia_eq_bot_of_unramified hUnramified2 (P.under (𝓞 L)) hUnderEq
    have h2 := frobenius_eq_of_isArithFrob hab (P.under (𝓞 L)) hUnderSpec _ h1
    rw [hUnderEq] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := arithFrob_smul_rootOfUnity_eq_pow (arithmeticFrobeniusOrOne K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem galois_eq_of_restrict_eq_and_root_eq {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (hFixTrivial : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply hFixTrivial
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end RayNormReciprocity

end Deduction2
