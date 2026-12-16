/- Reading edition
Defines FiniteRankModel.UltraLimit, builds ultraproducts under eventual mass bounds
and StrictMeasuredSystem limits for countably incomplete ultrafilters, and proves
lattice, matrix, block-sum, power, and lattice-ultraproduct mass convergence laws.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.C.CompleteValuedLatticeUltralimits
import P.Auxiliary.M.MeasuredSystemUltralimitCompleteness
import P.Auxiliary.P.ProductSubmodulePowers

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
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → relativeDimension (M := N) (hom.app ι A) = ultrafilterLimit 𝒰 fun i => relativeDimension (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass2 ≤ C
theorem exists_ultraproduct_of_eventually_bdd {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteRankModel.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass2 ≤ C) : ∃ N, Nonempty (UltraLimit 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := SystemUltralimits.exists_surjective_strict_of_complete 𝒰 (fun i => (M i).toMeasuredSystem)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have hProdSub : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) ⊥)) := fun ι _ S => by
    simpa only [SubmoduleModel.piSub_bot, φ.app_bot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_top, ← SubmoduleModel.piSub_top]
    exact le_of_tendsto (hProdSub Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = SubmoduleModel.piSub S := SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm
  exact (ultrafilterLimit_eq_of_tendsto ((ENNReal.tendsto_toReal (rel_ne_top (M := ⟨N, fin⟩) _ _)).comp (hProdSub ι S))).symm
theorem exists_ultraproduct_of_bdd {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteRankModel.{u} R) (C : ℝ) (h : ∀ i, (M i).mass2 ≤ C) :
    ∃ N, Nonempty (UltraLimit 𝒰 M N) := exists_ultraproduct_of_eventually_bdd 𝒰 M C (.of_forall h)
theorem exists_strict_limit_rel {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) (φ.app ι (SubmoduleModel.piSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  SystemUltralimits.exists_surjective_strict_of_complete 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem exists_strict_limit_rel_of_mem_iff {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) (A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := exists_strict_limit_rel 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = SubmoduleModel.piSub S from SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm,
    show B = SubmoduleModel.piSub T from SubmoduleModel.Sub.ext fun x => (hB x).trans SubmoduleModel.mem_piSub.symm]
  exact h ι S T

namespace UltraLimit
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R} (U : UltraLimit 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def submoduleClass (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleModel.piSub S)
theorem measure_class_eq_ultralimit (S : ∀ i, (M i).Sub ι) : relativeDimension (U.submoduleClass S) = ultrafilterLimit 𝒰 fun i => relativeDimension (S i) :=
  U.hDimPreserved ι S _ fun _ => SubmoduleModel.mem_piSub
theorem quotient_map_surjective : Function.Surjective (U.submoduleClass : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp SubmoduleModel.piSub_bijective.2
theorem class_inf (S T : ∀ i, (M i).Sub ι) : U.submoduleClass (S ⊓ T) = U.submoduleClass S ⊓ U.submoduleClass T :=
  (congrArg _ (SubmoduleModel.piSub_inf S T)).trans (U.hom.app_inf _ _)
theorem class_sup (S T : ∀ i, (M i).Sub ι) : U.submoduleClass (S ⊔ T) = U.submoduleClass S ⊔ U.submoduleClass T :=
  (congrArg _ (SubmoduleModel.piSub_sup S T)).trans (U.hom.app_sup _ _)
theorem class_top : U.submoduleClass (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ SubmoduleModel.piSub_top).trans U.hom.app_top
theorem class_bot : U.submoduleClass (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ SubmoduleModel.piSub_bot).trans U.hom.app_bot
theorem class_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.submoduleClass (fun i => (S i).map t) = (U.submoduleClass S).map t :=
  (congrArg _ (SubmoduleModel.piSub_map t S)).trans (U.hom.mapComm _ _)
theorem class_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.submoduleClass (fun i => (S i).comap2 t) = (U.submoduleClass S).comap2 t :=
  (congrArg _ (SubmoduleModel.piSub_comap t S)).trans (U.hom.comapComm _ _)
theorem class_block_sum (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.submoduleClass (fun i => (S i).blockSum (T i)) = (U.submoduleClass S).blockSum (U.submoduleClass T) := by
  simp only [SubmoduleModel.Sub.prod_eq_inf_comap, ← class_comap, ← class_inf]; rfl
theorem quotient_map_pow (S : ∀ i, (M i).Sub Unit) : U.submoduleClass (fun i => (S i).pow ι) = (U.submoduleClass S).pow ι :=
  (congrArg _ (SystemUltralimits.piSub_pow S)).trans (U.hom.app_pow _)
include U in
theorem eventually_sub_mass_bounded (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), AuxiliaryTheory.mass2 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [lattice_unitDim_pi]; gcongr⟩
def latticeUltraproduct (ι : Type) [Fintype ι] : CompleteValuedLattice.UltraLimit 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.submoduleClass, map_sup' := U.class_sup, map_inf' := U.class_inf }
  surj := U.quotient_map_surjective
  val_cls_eq_ultralimit := U.measure_class_eq_ultralimit
  bdd := U.eventually_sub_mass_bounded ι
@[simp] theorem lattice_ultraproduct_class (S : ∀ i, (M i).Sub ι) : (U.latticeUltraproduct ι).cls S = U.submoduleClass S := rfl
theorem class_monotone : Monotone (U.submoduleClass (ι := ι)) := OrderHomClass.mono (U.latticeUltraproduct ι).cls
theorem class_eq_of_eventually_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.submoduleClass S = U.submoduleClass T :=
  (U.latticeUltraproduct ι).class_eq_of_eventually_eq h
include U in
theorem tendsto_mass : Tendsto (fun i => (M i).mass2) 𝒰 (𝓝 N.mass2) := (U.latticeUltraproduct Unit).tendsto_mass
end UltraLimit
end FiniteRankModel

end AuxiliaryTheory
