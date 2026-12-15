/- Reading edition
For a cyclic extension, proves that sufficiently deep higher unit groups of the local
completion lie inside the subgroup of local norms from the tensor algebra.
-/

import Mathlib
import P.Analytic.L.LocalFilteredHilbertNinety
import P.Analytic.L.LocalConjugateFiltrationMultiplicativity
import P.Analytic.L.LocalHigherUnitGroups
import P.Analytic.T.TensorArithmeticActionLaws

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem higherUnits_le_localNormSubgroup (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → higherUnitSubgroup K v k ≤ localTensorNormSubgroup K M v := by
  classical
  obtain ⟨d, hDNeZero, hIntegralMultiple⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have hCastDNeZero : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hDNeZero
  have hConjugatesLinearIndependent : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) hCastDNeZero)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) hCastDNeZero • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := exists_localShiftPoint_mul_shift (v := v) (d • α₀) hConjugatesLinearIndependent hIntegralMultiple
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [higherUnitSubgroup, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have hUSubOneMem : (U : F ⊗[K] M) - 1 ∈ galoisOrbitLattice K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := smul_mem_of_valuation_le (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact localShiftPoint_antitone (d • α₀) (by omega) hs
  have hfix : act2 K M F σ U = U := by
    rw [hUc]; exact arithmetic_action_algebra_map σ _
  obtain ⟨w, -, hw⟩ := (filtered_hilbert90_local_tensor (d • α₀) hConjugatesLinearIndependent c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U hUSubOneMem hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
