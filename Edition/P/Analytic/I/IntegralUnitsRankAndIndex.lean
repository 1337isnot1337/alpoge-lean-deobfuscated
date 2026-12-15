/- Reading edition
Identifies integral units with their image in field units to get rank r1 + r2 − 1 and
finite torsion, then shows a torsion-free map from sum-zero vectors has finite-index image
plus torsion.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {M : Type} [Field M] [NumberField M]

private noncomputable def unitsEquiv : Additive (𝓞 M)ˣ ≃+ Additive (integralUnitsSubgroup M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance finite_integralUnits_module : Module.Finite ℤ (Additive (integralUnitsSubgroup M)) :=
  Module.Finite.equiv (unitsEquiv (M := M)).toIntLinearEquiv

private theorem finrank_integralUnits :
    Module.finrank ℤ (Additive (integralUnitsSubgroup M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (unitsEquiv (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem finite_torsion_integralUnits : Finite (AddCommGroup.torsion (Additive (integralUnitsSubgroup M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((unitsEquiv (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((unitsEquiv (M := M)).symm x.1) :=
      (unitsEquiv (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((unitsEquiv (M := M)).symm.injective h)

private theorem finrank_sumZero (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (sumZeroFunctions W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = sumZeroFunctions W := by
    ext f
    simp [s, sumZeroFunctions]
  have e : sumZeroFunctions W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem finiteIndex_range_sup_torsion (ψ : sumZeroFunctions (InfinitePlace M) →+ Additive (integralUnitsSubgroup M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (integralUnitsSubgroup M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (integralUnitsSubgroup M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_sumZero, finrank_integralUnits]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have hQuotientFinrankZero : Module.finrank ℤ (Additive (integralUnitsSubgroup M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (integralUnitsSubgroup M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hQuotientFinrankZero)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have hQuotientFinite : Finite (Additive (integralUnitsSubgroup M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at hQuotientFinite
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr hQuotientFinite
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
