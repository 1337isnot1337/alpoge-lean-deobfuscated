/- Reading edition
For K containing a primitive n-th root of unity and k above the p-adic valuation of n,
bounds the index of n-th powers joined with the level-k congruence subgroup by n²
N(p)^{v_p(n)}.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.P.PrimeValuationKernelInLocalUnits
import P.Analytic.R.ReductionOfLocalUnitsModuloPrimePower
import P.Analytic.P.PowerIndexBoundByTorsionCount
import P.Analytic.N.NthRootsModuloPrimePowerCount
import P.Analytic.P.PowerIndexBoundThroughValuationKernel
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem local_power_congruence_index_le {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index ≠ 0 ∧
      (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have hAtKLeAtZero : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 :=
    RayNormReciprocity.NormIndex.localCongruence_antitone p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := LocalUnitReduction.exists_valuation_hom_ker_le_units p hp
  obtain ⟨f, hf⟩ := LocalUnitReduction.exists_units_quotient_hom_ker_le p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := LocalUnitReduction.index_power_sup_le_card_torsion n f _ hf
  have h3 := LocalUnitReduction.card_roots_quotient_pow_le hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := LocalUnitReduction.index_power_sup_le_mul_of_ker_le hn g _ _ hg hAtKLeAtZero h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).subgroupOf (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end Deduction2.ZetaDivisibility.CoverStatement
