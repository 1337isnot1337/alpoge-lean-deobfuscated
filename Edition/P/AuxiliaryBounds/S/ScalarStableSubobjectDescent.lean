/- Reading edition
Proves scalar-stable subobjects are closed under meets, joins and matrix maps, that
descent through the embedding respects lattice operations, and that Frobenius lifts of
embedded subobjects are scalar stable.
-/

module
public import P.ZeroEstimates.P.PrimePlaceFactorSystem
public import P.ZeroEstimates.I.IdempotentSplittingDistributivity
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.L.LocalMapDefectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed2}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem scalarStable_inf {A B : T.Sub (κ × D)} (hA : IsScalarInvariant T ω A) (hB : IsScalarInvariant T ω B) :
    IsScalarInvariant T ω (A ⊓ B) := fun a =>
  le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans (hA a)) ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (hB a))

theorem scalarStable_sup {A B : T.Sub (κ × D)} (hA : IsScalarInvariant T ω A) (hB : IsScalarInvariant T ω B) :
    IsScalarInvariant T ω (A ⊔ B) := fun a => by
  have e : regSmul T ω a (A ⊔ B) = regSmul T ω a A ⊔ regSmul T ω a B := SubmoduleModel.Sub.map_sup2 _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem scalarStable_matrixMap [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : IsScalarInvariant T ω A) :
    IsScalarInvariant T ω (regMap T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold regSmul regMap
  rw [SubmoduleModel.Sub.map_map2, ← reg_mul, hc, reg_mul, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (hA a)

end Stable

theorem pow_map_int_matrix_le {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [arithmeticAction_apply, Finset.sum_apply]

namespace ScalarStableDescent
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed2} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (placeData : ScalarStableDescent T ω P 𝔓 u f)

theorem scalarStable_J (A : placeData.T'.Sub κ) : IsScalarInvariant T ω (placeData.J κ A) := (placeData.transfer6 _).1 ⟨A, rfl⟩

theorem J_descend {S : T.Sub (κ × D)} (hS : IsScalarInvariant T ω S) : placeData.J κ (placeData.invJ S) = S := by
  obtain ⟨A, hA⟩ := (placeData.transfer6 S).2 hS
  have h : ∃ A, placeData.J κ A = S := ⟨A, hA⟩
  unfold invJ
  rw [dif_pos h]
  exact h.choose_spec

theorem J_inf2 (A B : placeData.T'.Sub κ) : placeData.J κ (A ⊓ B) = placeData.J κ A ⊓ placeData.J κ B := by
  have hC := placeData.J_descend (scalarStable_inf (placeData.scalarStable_J A) (placeData.scalarStable_J B))
  have key : A ⊓ B = placeData.invJ (placeData.J κ A ⊓ placeData.J κ B) := by
    apply le_antisymm
    · apply (placeData.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((placeData.J κ).monotone inf_le_left) ((placeData.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (placeData.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (placeData.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem J_sup2 (A B : placeData.T'.Sub κ) : placeData.J κ (A ⊔ B) = placeData.J κ A ⊔ placeData.J κ B := by
  have hC := placeData.J_descend (scalarStable_sup (placeData.scalarStable_J A) (placeData.scalarStable_J B))
  have key : A ⊔ B = placeData.invJ (placeData.J κ A ⊔ placeData.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (placeData.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (placeData.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (placeData.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((placeData.J κ).monotone le_sup_left) ((placeData.J κ).monotone le_sup_right)
  rw [key, hC]

end ScalarStableDescent

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem isPadicScaling_place (ℓ : Nat.Primes) : (h.A.pl ℓ).T.isPadicScaling ℓ := fun S hS q hq => h.A.shiftOverlap ℓ S hS q hq

theorem toF_smul_one {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem map_smul_matrix_le {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_map, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, AuxiliaryTheory.arithmeticAction_smul_apply, AuxiliaryTheory.arithmeticAction_one_apply]
  exact S.1.smul_mem c hx

theorem map_smul_one_eq_self {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.map_smul_matrix_le S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [SubmoduleModel.Sub.map_map2, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          SubmoduleModel.Sub.map_one2]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := SubmoduleModel.Sub.map_mono2 _ (h.map_smul_matrix_le S _)

theorem e_map_toF {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (intMatrixCast ℚ (reg2 h.ω t)) := by
  rw [h.e_map, reg_toF_eq_map_intCast h.ω h.b h.b_eq]

theorem e_comap_toF {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.comap2 (toF t)) = (h.e κ' S).comap2 (intMatrixCast ℚ (reg2 h.ω t)) := by
  rw [h.baseCompat2, reg_toF_eq_map_intCast h.ω h.b h.b_eq]

theorem scalarStable_frobeniusLift (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    IsScalarInvariant (h.A.pl ℓ).T h.ω (h.A.placeImage ℓ (h.e κ S)) := fun a => by
  unfold regSmul regMap
  calc (h.A.placeImage ℓ (h.e κ S)).map (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.placeImage ℓ ((h.e κ S).map (intMatrixCast ℚ (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.map_frobenius_lift2 ℓ _ _
    _ = h.A.placeImage ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.e_map_toF]
    _ ≤ h.A.placeImage ℓ (h.e κ S) := by
        apply (h.A.placeImage ℓ).monotone
        apply OrderHomClass.mono
        rw [toF_smul_one]
        exact h.map_smul_matrix_le S _

theorem frobeniusLift_sup_basic (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.basicSubs) (hU' : U' ∈ h.W.basicSubs) :
    h.A.placeImage ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.placeImage ℓ (h.e Unit U) ⊔ h.A.placeImage ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.filtrationStep x a hx, h.filtrationStep x' a' hx', h.cellMap, h.cellMap, h.A.lift_stack, h.A.lift_stack]
  have hs : SubmoduleModel.Sub.stack (fun _ : h.D => (h.A.F x).step a) ⊔ SubmoduleModel.Sub.stack (fun _ : h.D => (h.A.F x').step a') =
      SubmoduleModel.Sub.stack (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (SubmoduleModel.Sub.pi_sup (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.lift_stack, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact SubmoduleModel.Sub.pi_sup (fun _ : h.D => h.A.placeImage ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.placeImage ℓ ((h.A.F x').step a'))

end Ext

end ZeroEstimates.Field
