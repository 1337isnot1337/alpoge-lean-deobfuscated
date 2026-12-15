/- Reading edition
For a cyclic extension, shows the local norm index at p is at least the degree divided by
the number of primes above p, eventually in k and for every k when p is unramified.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.U.UnramifiedLocalNormIndexLowerBound
import P.Analytic.L.LocalNormIndexUpperBound
import P.Analytic.L.LocalNormsContainHigherUnits
import P.Analytic.L.LocalNormIndexCyclicExtension
import P.Analytic.T.TensorNormOfPureElement

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem localIndex_ge_degree_div_primesAbove (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / primesAboveCount K M p ≤ localUnitNormIndex K M p k) ∧
      (¬ isRamifiedPrime K M p → ∀ k, Module.finrank K M / primesAboveCount K M p ≤ localUnitNormIndex K M p k) := by
  refine ⟨?_, fun hunr k => CyclicFiltration.degree_div_primesAbove_le_localIndex p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := CyclicFiltration.higherUnits_le_localNormSubgroup (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ CyclicFiltration.localTensorNormSubgroup K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, CyclicFiltration.normFromZero_one_tmul]
    rfl
  have h1 := (CyclicFiltration.higherUnits_sup_index_le (M := M) v k (CyclicFiltration.localTensorNormSubgroup K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), CyclicFiltration.localTensorNormSubgroup_index_eq hcyc] at h1
  exact h1

end NormIndex

end RayNormReciprocity

end Deduction2
