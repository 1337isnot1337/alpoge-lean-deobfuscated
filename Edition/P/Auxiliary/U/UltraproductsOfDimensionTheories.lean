/- Reading edition
Defines ultralimits of bounded dimension theories through a surjective homomorphism from
the product system, proves existence, and shows the induced class map preserves lattice
operations, matrix images, powers and dimension limits.
-/

module

public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.U.UltralimitsOfValuedLattices
import P.Auxiliary.M.MeasuredSystemUltralimits
import P.Auxiliary.S.StackedPowerCommutation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
structure UltraLimit {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteRankModel.{u} R) (N : FiniteRankModel.{u} R) where
  hom : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  hDimPreserved : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      size2 (M := N) (hom.app ι A) = exists_ultrafilter_limit 𝒰 fun i => size2 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass2 ≤ C

private theorem eq_piSub_of_mem_iff {I ι : Type} {M : I → SubmoduleModel.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (SubmoduleModel.stack M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = SubmoduleModel.piSub S :=
  SubmoduleModel.Sub.ext fun x => by rw [h, SubmoduleModel.mem_piSub]

theorem exists_ultraproduct_of_eventually_bdd {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteRankModel.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass2 ≤ C) : ∃ N, Nonempty (UltraLimit 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := Ultralimit2.exists_surjective_strict_of_complete 𝒰 (fun i => (M i).toMeasuredSystem)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [SubmoduleModel.piSub_top, SubmoduleModel.piSub_bot, SubmoduleModel.Hom.app_top, SubmoduleModel.Hom.app_bot] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : FiniteRankModel.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, hDimPreserved := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [SubmoduleModel.piSub_bot, SubmoduleModel.Hom.app_bot, ← eq_piSub_of_mem_iff hA] at key
  exact (ultrafilterLimit_eq_of_tendsto ((ENNReal.tendsto_toReal (rel_ne_top (M := N') _ _)).comp key)).symm

theorem exists_ultraproduct_of_bdd {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteRankModel.{u} R) (C : ℝ)
    (h : ∀ i, (M i).mass2 ≤ C) :
    ∃ N, Nonempty (UltraLimit 𝒰 M N) :=
  exists_ultraproduct_of_eventually_bdd 𝒰 M C (Filter.Eventually.of_forall h)

theorem exists_strict_limit_rel {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) (φ.app ι (SubmoduleModel.piSub T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact Ultralimit2.exists_surjective_strict_of_complete 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem exists_strict_limit_rel_of_mem_iff {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) (A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := exists_strict_limit_rel 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => eq_piSub_of_mem_iff hA ▸ eq_piSub_of_mem_iff hB ▸ hlim ι S T⟩

namespace UltraLimit
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R} (U : UltraLimit 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def weightLevelSet (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleModel.piSub S)
theorem measure_class_eq_ultralimit (S : ∀ i, (M i).Sub ι) : size2 (U.weightLevelSet S) = exists_ultrafilter_limit 𝒰 fun i => size2 (S i) :=
  U.hDimPreserved ι S _ fun _ => SubmoduleModel.mem_piSub
theorem quotient_map_surjective : Function.Surjective (U.weightLevelSet : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨SubmoduleModel.piComponent A, by rw [weightLevelSet, SubmoduleModel.piSub_piComponent]⟩
theorem class_inf (S T : ∀ i, (M i).Sub ι) : U.weightLevelSet (S ⊓ T) = U.weightLevelSet S ⊓ U.weightLevelSet T := by
  rw [weightLevelSet, SubmoduleModel.piSub_inf, SubmoduleModel.Hom.app_inf]; rfl
theorem class_sup (S T : ∀ i, (M i).Sub ι) : U.weightLevelSet (S ⊔ T) = U.weightLevelSet S ⊔ U.weightLevelSet T := by
  rw [weightLevelSet, SubmoduleModel.piSub_sup, SubmoduleModel.Hom.app_sup]; rfl
theorem class_top : U.weightLevelSet (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [weightLevelSet, SubmoduleModel.piSub_top, SubmoduleModel.Hom.app_top]
theorem class_bot : U.weightLevelSet (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [weightLevelSet, SubmoduleModel.piSub_bot, SubmoduleModel.Hom.app_bot]
theorem class_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.weightLevelSet (fun i => (S i).map t) = (U.weightLevelSet S).map t := by
  rw [weightLevelSet, weightLevelSet, SubmoduleModel.piSub_map, U.hom.mapComm]
theorem class_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.weightLevelSet (fun i => (S i).comap2 t) = (U.weightLevelSet S).comap2 t := by
  rw [weightLevelSet, weightLevelSet, SubmoduleModel.piSub_comap, U.hom.comapComm]
theorem class_block_sum (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.weightLevelSet (fun i => (S i).blockSum (T i)) = (U.weightLevelSet S).blockSum (U.weightLevelSet T) := by
  rw [weightLevelSet, weightLevelSet, weightLevelSet, ← SubmoduleModel.Hom.app_prod]
  exact congrArg _ (SubmoduleModel.Sub.ext fun x => by simp only [SubmoduleModel.mem_piSub, SubmoduleModel.Sub.mem_prod2, forall_and])
theorem quotient_map_pow (S : ∀ i, (M i).Sub Unit) : U.weightLevelSet (fun i => (S i).pow ι) = (U.weightLevelSet S).pow ι := by
  rw [weightLevelSet, weightLevelSet, Ultralimit2.piSub_pow, SubmoduleModel.Hom.app_pow]
include U in
theorem eventually_sub_mass_bounded (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), AuxiliaryTheory.mass2 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [lattice_unitDim_pi]; gcongr⟩
def ultraLimitSub (ι : Type) [Fintype ι] : CompleteValuedLattice.UltraLimit 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.weightLevelSet, map_sup' := U.class_sup, map_inf' := U.class_inf }
  surj := U.quotient_map_surjective
  bounded7 := fun a => (val_eq_dim _).trans (U.measure_class_eq_ultralimit a)
  bdd := U.eventually_sub_mass_bounded ι
@[simp] theorem lattice_ultraproduct_class (S : ∀ i, (M i).Sub ι) : (U.ultraLimitSub ι).cls S = U.weightLevelSet S := rfl
theorem weight_level_set_mono : Monotone (U.weightLevelSet (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (SubmoduleModel.piSub_le_iff.2 h)
theorem class_eq_of_eventually_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.weightLevelSet S = U.weightLevelSet T :=
  (U.ultraLimitSub ι).class_eq_of_eventually_eq h
include U in
theorem tendsto_mass : Tendsto (fun i => (M i).mass2) 𝒰 (𝓝 N.mass2) := by
  simpa only [lattice_unitDim_eq] using (U.ultraLimitSub Unit).tendsto_mass
end UltraLimit
end FiniteRankModel

end AuxiliaryTheory
