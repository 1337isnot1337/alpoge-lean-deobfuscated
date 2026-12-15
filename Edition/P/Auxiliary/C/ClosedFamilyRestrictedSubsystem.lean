/- Reading edition
Defines families of submodules closed under lattice and matrix operations, builds the
restricted submodule system they determine with its inclusion morphism and lifting
property, and transfers measured and completeness structure.
-/

module

public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M N : SubmoduleModel.{u} R} {ι : Type} [hι : Fintype ι]

structure IsClosedFamily (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap2 t ∈ C ι

theorem generated_closed (𝒰 : Set (M.Sub Unit)) : IsClosedFamily fun ι _ => {A | Generated 𝒰 ι A} where
  bot ι _ := Generated.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace IsClosedFamily
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mem_subsystem_iff (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : IsClosedFamily C)
include h

theorem isSubmoduleSystem :
    IsSubmoduleSystem R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, hDisjoint13⟩ ⟨hb, ResidueBox⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf hDisjoint13 ResidueBox⟩
  sup_mem := fun ⟨ha, hDisjoint13⟩ ⟨hb, ResidueBox⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup hDisjoint13 ResidueBox⟩
  map_mem t := fun ⟨ha, hDisjoint13⟩ => ⟨M.map_mem t ha, fun {_} => h.map t hDisjoint13⟩
  closedUnderReindexing := by
    rintro ι κ i₁ _ t B ⟨hb, ResidueBox⟩
    refine ⟨M.closedUnderReindexing t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t ResidueBox

def rankStructure : SubmoduleModel.{u} R :=
  SubmoduleModel.of_dist_le2 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.isSubmoduleSystem

def genericFiberProjection : h.rankStructure.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl

theorem range_projection_eq : Set.range (h.genericFiberProjection.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mem_subsystem_iff A).2 hA⟩, rfl⟩⟩

theorem mem_of_generated {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : Generated 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.rankStructure where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (mem_subsystem_iff _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  mapComm t A := Subtype.ext (congrArg Subtype.val (φ.mapComm t A) :)
  comapComm t A := Subtype.ext (congrArg Subtype.val (φ.comapComm t A) :)
end IsClosedFamily

theorem Hom.generated_image_isClosedFamily (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    IsClosedFamily fun ι _ => {B | ∃ A, Generated 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, Generated.bot ι, φ.app_bot⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.app_inf, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.app_sup, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.mapComm, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.comap2 t, hB.comap t, by rw [φ.comapComm, e]⟩

theorem Hom.exists_generated_preimage (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : Generated 𝒰 ι B) :
    ∃ A, Generated 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.generated_image_isClosedFamily 𝒱).mem_of_generated (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubmoduleModel

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem closure_isClosedFamily (h : SubmoduleModel.IsClosedFamily C) :
    SubmoduleModel.IsClosedFamily fun ι _ => ValuedLattice.valClosure (L := M.Sub ι) (C ι) where
  bot ι _ := ValuedLattice.subset_valClosure _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := ValuedLattice.infClosed_valClosure (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := ValuedLattice.supClosed_valClosure (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (dist_map_le2 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.comap2 t, h.comap t hB, (dist_comap_le t A B).trans_lt hAB⟩

theorem isMeasuredSystem_projection (h : SubmoduleModel.IsClosedFamily C) :
    IsMeasuredSystem h.rankStructure fun A B => M.rel (h.genericFiberProjection.app _ A) (h.genericFiberProjection.app _ B) where
  rel_eq_zero_of_le hAB := M.rel_eq_zero_of_le (h.genericFiberProjection.mono hAB)
  rel_refl A B := (h.genericFiberProjection.app_inf A B).symm ▸ M.rel_refl _ _
  rel_add hCB hBA := M.rel_add (h.genericFiberProjection.mono hCB) (h.genericFiberProjection.mono hBA)
  rel_map t A B := by rw [SubmoduleModel.Hom.app_sup, h.genericFiberProjection.mapComm, h.genericFiberProjection.comapComm]; exact M.rel_map t _ _

theorem mem_closure_of_rel_tendsto_zero {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ValuedLattice.valClosure s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, rel_ne_top, rel_toReal, ValuedLattice.valDist_eq_rel_add_rel, add_comm] using hn

theorem subsystem_isStrictCompleteFinite (h : SubmoduleModel.IsClosedFamily C)
    (hc : ∀ ι [Fintype ι], ValuedLattice.valClosure (L := M.Sub ι) (C ι) ⊆ C ι) : IsStrictCompleteFinite
    (MeasuredSystem.of_dist_le2 h.rankStructure (fun A B => M.rel (h.genericFiberProjection.app _ A) (h.genericFiberProjection.app _ B)) (isMeasuredSystem_projection h)) where
  strict hAB := M.strict hAB
  fin := rel_ne_top _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.genericFiberProjection.app ι (A n)) (fun _ _ hmn => h.genericFiberProjection.mono (hA hmn)) hb
        exact ⟨⟨B.1, (SubmoduleModel.IsClosedFamily.mem_subsystem_iff B).2 <| hc ι <| mem_closure_of_rel_tendsto_zero
          (A := (h.genericFiberProjection.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.genericFiberProjection.app ι (A n)) (fun _ _ hmn => h.genericFiberProjection.mono (hA hmn)) hb
        exact ⟨⟨B.1, (SubmoduleModel.IsClosedFamily.mem_subsystem_iff B).2 <| hc ι <| mem_closure_of_rel_tendsto_zero
          (A := (h.genericFiberProjection.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end FiniteRankModel

end AuxiliaryTheory
