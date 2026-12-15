/- Reading edition
States that every Hecke character over a number field divides the Dedekind zeta function
of some number field in the analytic sense.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.H.HeckeCharactersHaveFiniteOrder
import P.Analytic.A.AbelianTotallyComplexCyclotomicExtension
import P.Analytic.B.BaseChangeToTotallyComplexField
import P.Analytic.K.KummerRealizationOfFiniteOrderCharacter
import P.Analytic.R.RealizedGaloisCharacterDividesZeta
import P.Analytic.Z.ZetaDivisibilityAwayFromFiniteSet
import P.Analytic.D.DescentOfZetaDivisibilityFromAbelianLift
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.G.GaloisCharacterRealization
import P.Analytic.H.HeckeContinuationAndGrowthAssembly

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_field_dividesDedekindZeta {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), dividesDedekindZeta c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := exists_pow_eq_one_on_coprime c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := exists_abelian_totally_complex_root_of_unity K hn
  obtain ⟨c', hcMod, hc'⟩ := exists_hecke_character_comp_rel_norm hK' c
  have hCharPowOne : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have hcNeZero : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have hRelNormNeBot : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have hRelNormCoprime : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply hcNeZero
      rw [hc' I]
      exact (c.eq_zero_iff _ hRelNormNeBot).mpr hnc
    rw [hc' I, pow_mul, hc _ hRelNormNeBot hRelNormCoprime, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := exists_kummer_realization hn hζ c' hCharPowOne
  have hr : galoisCharacterRealization := Deduction2.exists_character_of_extension
  have hhk : heckeAnalyticContinuation := Deduction2.character_result
  have hMaxIdeals : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (Chebotarev.realizingHeckeCharacter hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨hRam, hVal⟩ := hψ p hp hap
    obtain ⟨Q, hQMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := hQLiesOver.over.symm
    have hFrob := RayNormReciprocity.inertia_eq_bot_of_unramified hRam Q hQ
    have hσ := RayNormReciprocity.isArithFrob_frobenius hab hp hRam Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (RayNormReciprocity.arithmeticFrobeniusOrOne K' L p) hσ
    have hInertiaTrivial : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [hFrob, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos hInertiaTrivial, hQ] at hd
    rw [hVal]
    exact hd.symm
  have hCond : dividesDedekindZeta c' L :=
    dividesDedekindZeta_of_eq_away_from hhk a ha hMaxIdeals (realization_dividesDedekindZeta hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, dividesDedekindZeta_of_lift hr hhk hab' c c' hc' hCond⟩

end

end Deduction2.ZetaDivisibility
