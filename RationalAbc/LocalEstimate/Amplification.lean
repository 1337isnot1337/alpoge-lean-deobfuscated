import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# Finite powers of a valued space

A point in the amplified model is a tuple of old points indexed by κ.
For a subspace with outer coordinates ι, uncurry the two indices to
ι × κ and read its relative length in the original space. A matrix
on the outer coordinates acts in exactly the same way in each copy.

The homomorphism repeats an old constraint independently at each
coordinate. Its image has no diagonal equalities between the copies.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

-- A block diagonal matrix, written in the order (outer, copy).
-- Project 11 · P.M21928 · lines 15–49
open Classical in
def repeatMatrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def uncurrySubmodule : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_uncurrySubmodule {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ uncurrySubmodule A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem matrixAction_repeatMatrix (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => matrixAction W (repeatMatrix κ t) x (j, k)) = matrixAction (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [matrixAction_apply, repeatMatrix, Fintype.sum_prod_type, Finset.sum_apply]

theorem uncurrySubmodule_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    uncurrySubmodule (B.comap (matrixAction (κ → W) t)) = (uncurrySubmodule B).comap (matrixAction W (repeatMatrix κ t)) := by
  ext x
  rw [mem_uncurrySubmodule, Submodule.mem_comap, Submodule.mem_comap, mem_uncurrySubmodule, matrixAction_repeatMatrix]

theorem uncurrySubmodule_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    uncurrySubmodule (A.map (matrixAction (κ → W) t)) = (uncurrySubmodule A).map (matrixAction W (repeatMatrix κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (matrixAction_repeatMatrix t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (matrixAction_repeatMatrix t x).symm⟩
end Module

namespace SubmoduleModel
variable (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ]

-- The allowed submodules are closed under all coordinate maps.
-- Project 11 · P.M21928 · lines 55–67
theorem amplification_laws : IsSubmoduleSystem R (κ → M.W) fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, uncurrySubmodule_map]; exact M.map_mem _ hA
  comap_mem t _ hB := by
    rw [Set.mem_ofPred_eq, uncurrySubmodule_comap]; exact M.comap_mem _ hB

def amplification : SubmoduleModel.{u} R := ofLaws (κ → M.W) (fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)}) (amplification_laws M κ)

variable {M κ} [Fintype ι] [Fintype ι']

-- Flattening also transports the order on allowed subspaces.
-- Project 11 · P.M21928 · lines 71–89
def flattenBlock : (M.amplification κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨uncurrySubmodule (W := M.W) A.1, A.2⟩
  invFun B := ⟨(uncurrySubmodule (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (uncurrySubmodule.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((uncurrySubmodule (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((uncurrySubmodule (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (uncurrySubmodule (W := M.W)).le_iff_le

theorem mem_flattenBlock {A : (M.amplification κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flattenBlock A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem mem_flattenBlock_symm {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flattenBlock.symm B : (M.amplification κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flattenBlock.apply_symm_apply B, mem_flattenBlock, flattenBlock.symm_apply_apply]

theorem flattenBlock_map (t : Matrix ι' ι R) (A : (M.amplification κ).Sub ι) : flattenBlock (A.map t) = (flattenBlock A).map (repeatMatrix κ t) :=
  Subtype.ext (uncurrySubmodule_map (W := M.W) t A.1)

theorem flattenBlock_comap (t : Matrix ι' ι R) (B : (M.amplification κ).Sub ι') :
    flattenBlock (B.comap2 t) = (flattenBlock B).comap2 (repeatMatrix κ t) := Subtype.ext (uncurrySubmodule_comap (W := M.W) t B.1)

-- Each column separately satisfies the original condition.
-- Project 11 · P.M21928 · lines 91–114
def repeatSubspace (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.amplification κ).Sub ι := flattenBlock.symm (Sub.stack fun _ : κ => A)

theorem flattenBlock_repeatSubspace (A : M.Sub ι) : flattenBlock (repeatSubspace κ A) = Sub.stack fun _ : κ => A := flattenBlock.apply_symm_apply _

theorem mem_repeatSubspace {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (repeatSubspace κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  mem_flattenBlock_symm.trans Sub.mem_pi

omit [Fintype κ] [Fintype ι'] in
theorem matrixAction_component (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => matrixAction (κ → M.W) t x j k) = matrixAction M.W t fun i => x i k := by
  funext j
  simp [matrixAction_apply, Finset.sum_apply]

theorem repeatSubspace_comap (t : Matrix ι' ι R) (B : M.Sub ι') : repeatSubspace κ (B.comap2 t) = (repeatSubspace κ B).comap2 t :=
  Sub.ext fun x => mem_repeatSubspace.trans <| Iff.symm <| mem_repeatSubspace.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (matrixAction_component t x k))

theorem repeatSubspace_map (t : Matrix ι' ι R) (A : M.Sub ι) : repeatSubspace κ (A.map t) = (repeatSubspace κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.mem_map2.1 (mem_repeatSubspace.1 hy k)
    exact ⟨fun i k => x k i, mem_repeatSubspace.2 hx,
      funext fun j => funext fun k => congrFun ((matrixAction_component t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_repeatSubspace.2 fun k => ⟨_, mem_repeatSubspace.1 hx k, (matrixAction_component t x k).symm⟩

-- Repeat every subspace, preserving the lattice operations.
-- Project 11 · P.M21928 · lines 116–124
def amplificationHom (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.amplification κ) where
  app _ _ :=
    { toFun := repeatSubspace κ
      map_sup' A B := by rw [repeatSubspace, Sub.pi_sup, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [repeatSubspace, Sub.pi_inf, OrderIso.map_inf]; rfl
      map_top' := by rw [repeatSubspace, Sub.pi_top, OrderIso.map_top]
      map_bot' := by rw [repeatSubspace, Sub.pi_bot, OrderIso.map_bot] }
  mapComm := repeatSubspace_map
  comapComm := repeatSubspace_comap
end SubmoduleModel

namespace ValuedSpace
variable (M : ValuedSpace.{u} R) (κ : Type) [Fintype κ]
open SubmoduleModel

-- Lengths and completeness are transported by the same order isomorphism.
-- Project 11 · P.M21928 · lines 131–156
theorem amplification_measured : IsMeasuredSystem (M.toSubmoduleModel.amplification κ) fun A B => M.rel (flattenBlock A) (flattenBlock B) where
  relative_zero h := M.relative_zero (flattenBlock.monotone h)
  rel_inf_right_eq A B := by rw [OrderIso.map_inf, M.rel_inf_right_eq]
  rel_add h h' := M.rel_add (flattenBlock.monotone h) (flattenBlock.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flattenBlock_map, flattenBlock_comap, M.rel_map]

theorem amplification_valued :
    IsStrictCompleteFinite (MeasuredSystem.ofLaws (M.toSubmoduleModel.amplification κ) (fun A B => M.rel (flattenBlock A) (flattenBlock B)) (amplification_measured M κ)) where
  strict h := flattenBlock.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flattenBlock (A n)) (flattenBlock.monotone.comp mono) fin
        exact ⟨flattenBlock.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flattenBlock (A n)) (flattenBlock.monotone.comp_antitone anti) fin
        exact ⟨flattenBlock.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := rel_ne_top _ _

def amplification : ValuedSpace.{u} R :=
  ValuedSpace.ofLaws (MeasuredSystem.ofLaws (M.toSubmoduleModel.amplification κ) (fun A B => M.rel (flattenBlock A) (flattenBlock B)) (amplification_measured M κ)) (amplification_valued M κ)

variable {M κ} [Fintype ι]

theorem length_amplification (A : (M.toSubmoduleModel.amplification κ).Sub ι) : subspaceLength (M := M.amplification κ) A = subspaceLength (M := M) (flattenBlock A) := by
  change (M.rel (flattenBlock A) (flattenBlock ⊥)).toReal = _
  rw [OrderIso.map_bot, subspaceLength]
end ValuedSpace
end RationalAbcReading.LocalGeometry.LinearSystems
