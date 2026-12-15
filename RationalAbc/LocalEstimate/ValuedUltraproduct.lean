import RationalAbc.LocalEstimate.SystemUltraproduct
import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# An ultraproduct compatible with all finite coordinate systems

Keep the quotient homomorphism from the stacked system so that linear
maps between different finite coordinate sets remain available. At Unit,
the eventual bound on total values makes the relative value of top
over bottom finite in the quotient. This justifies passing to real
lengths, so the image of each componentwise subspace has length equal
to the ultralimit of its lengths in the factors.

The component at each finite coordinate set is surjective and gives
a lattice ultraproduct. The second countable-incompleteness result
allows the stacked subspaces to be specified by membership in each factor.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace
universe u
variable {R : Type} [CommRing R]

-- Project 11 · P.M64110 · lines 18–23
structure Ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → ValuedSpace.{u} R) (N : ValuedSpace.{u} R) where
  hom : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  length_image : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → subspaceLength (M := N) (hom.app ι A) = realUltralimit 𝒰 fun i => subspaceLength (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).totalValue ≤ C

-- Project 11 · P.M64110 · lines 24–40
theorem exists_ultraproduct_of_eventually {I : Type} (𝒰 : Ultrafilter I) (M : I → ValuedSpace.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).totalValue ≤ C) : ∃ N, Nonempty (Ultraproduct 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := SystemUltraproduct.exists_strict_quotient 𝒰 (fun i => (M i).toMeasuredSystem)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have tendsto_length : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) ⊥)) := fun ι _ S => by
    simpa only [SubmoduleModel.piSub_bot, φ.app_bot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_top, ← SubmoduleModel.piSub_top]
    exact le_of_tendsto (tendsto_length Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = SubmoduleModel.piSub S := SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm
  exact (realUltralimit_eq ((ENNReal.tendsto_toReal (rel_ne_top (M := ⟨N, fin⟩) _ _)).comp (tendsto_length ι S))).symm
theorem exists_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → ValuedSpace.{u} R) (C : ℝ) (h : ∀ i, (M i).totalValue ≤ C) :
    ∃ N, Nonempty (Ultraproduct 𝒰 M N) := exists_ultraproduct_of_eventually 𝒰 M C (.of_forall h)

-- Project 11 · P.M64110 · lines 41–58
theorem exists_strict_of_countably_incomplete {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) (φ.app ι (SubmoduleModel.piSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  SystemUltraproduct.exists_strict_quotient 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem exists_strict_of_components {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) (A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := exists_strict_of_countably_incomplete 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = SubmoduleModel.piSub S from SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm,
    show B = SubmoduleModel.piSub T from SubmoduleModel.Sub.ext fun x => (hB x).trans SubmoduleModel.mem_piSub.symm]
  exact h ι S T

-- Project 11 · P.M64110 · lines 60–73
namespace Ultraproduct
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ValuedSpace.{u} R} {N : ValuedSpace.{u} R} (U : Ultraproduct 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def subspaceClass (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleModel.piSub S)
theorem length_class (S : ∀ i, (M i).Sub ι) : subspaceLength (U.subspaceClass S) = realUltralimit 𝒰 fun i => subspaceLength (S i) :=
  U.length_image ι S _ fun _ => SubmoduleModel.mem_piSub
theorem class_surjective : Function.Surjective (U.subspaceClass : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp SubmoduleModel.piSub_bijective.2
theorem class_inf (S T : ∀ i, (M i).Sub ι) : U.subspaceClass (S ⊓ T) = U.subspaceClass S ⊓ U.subspaceClass T :=
  (congrArg _ (SubmoduleModel.piSub_inf S T)).trans (U.hom.app_inf _ _)
theorem class_sup (S T : ∀ i, (M i).Sub ι) : U.subspaceClass (S ⊔ T) = U.subspaceClass S ⊔ U.subspaceClass T :=
  (congrArg _ (SubmoduleModel.piSub_sup S T)).trans (U.hom.app_sup _ _)
theorem class_top : U.subspaceClass (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ SubmoduleModel.piSub_top).trans U.hom.app_top
theorem class_bot : U.subspaceClass (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ SubmoduleModel.piSub_bot).trans U.hom.app_bot

-- Project 11 · P.M64110 · lines 74–83
theorem class_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.subspaceClass (fun i => (S i).map t) = (U.subspaceClass S).map t :=
  (congrArg _ (SubmoduleModel.piSub_map t S)).trans (U.hom.mapComm _ _)
theorem class_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.subspaceClass (fun i => (S i).comap2 t) = (U.subspaceClass S).comap2 t :=
  (congrArg _ (SubmoduleModel.piSub_comap t S)).trans (U.hom.comapComm _ _)
theorem class_blockSum (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.subspaceClass (fun i => (S i).blockSum (T i)) = (U.subspaceClass S).blockSum (U.subspaceClass T) := by
  simp only [SubmoduleModel.Sub.prod_eq_inf_comap, ← class_comap, ← class_inf]; rfl
theorem class_pow (S : ∀ i, (M i).Sub Unit) : U.subspaceClass (fun i => (S i).pow ι) = (U.subspaceClass S).pow ι :=
  (congrArg _ (SystemUltraproduct.piSub_pow S)).trans (U.hom.app_pow _)

-- Project 11 · P.M64110 · lines 84–99
include U in
theorem bounded_total (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), LinearSystems.totalValue ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [totalValue_subspaces]; gcongr⟩
def lattice (ι : Type) [Fintype ι] : CompleteValuedLattice.Ultraproduct 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.subspaceClass, map_sup' := U.class_sup, map_inf' := U.class_inf }
  surj := U.class_surjective
  val_cls := U.length_class
  bdd := U.bounded_total ι
@[simp] theorem lattice_cls (S : ∀ i, (M i).Sub ι) : (U.lattice ι).cls S = U.subspaceClass S := rfl
theorem class_monotone : Monotone (U.subspaceClass (ι := ι)) := OrderHomClass.mono (U.lattice ι).cls
theorem cls_eq_of_eventuallyEq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.subspaceClass S = U.subspaceClass T :=
  (U.lattice ι).cls_eq_of_eventuallyEq h
include U in
theorem tendsto_totalValue : Tendsto (fun i => (M i).totalValue) 𝒰 (𝓝 N.totalValue) := (U.lattice Unit).tendsto_totalValue
end Ultraproduct

end RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace
