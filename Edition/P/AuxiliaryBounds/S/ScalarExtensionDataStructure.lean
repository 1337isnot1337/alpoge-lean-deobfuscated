/- Reading edition
Defines data for extending a ℚ-model to a number field L through a basis, consisting of an
injective lattice embedding multiplying dimension by the basis size and surjecting onto
L-stable subobjects, and asserts existence.
-/

module
public import P.AuxiliaryBounds.S.ScalarExtensionDimensionTheory

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

structure ScalarExtensionData (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticModel) where
  M : FiniteRankModel.{0} L
  mass : M.mass2 = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  eqMap : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteRankModel.size2 (e κ S) = Fintype.card D * FiniteRankModel.size2 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (reg2 b t)
  baseCompat2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.comap2 t) = (e κ' S).comap2 (reg2 b t)
  hAdmissible34 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), BoundedTensorSublattice b A (e κ S)
  compatMap : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), BoundedTensorSublattice b A S → ∃ S', e κ S' = S

theorem ScalarExtensionData.nonempty_of_card_le2 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticModel) : Nonempty (ScalarExtensionData L b A) := by
  exact ⟨⟨ScalarExtension4.extendedDimension b A, ScalarExtension4.extended_mass_eq_one,
    fun κ _ => ScalarExtension4.flattenHom2 κ, fun _ _ => ScalarExtension4.flatten_injective,
    fun S => ScalarExtension4.dim_flatten_eq_mul S, fun t S => ScalarExtension4.flatten_map t S,
    fun t S => ScalarExtension4.flatten_comap t S, fun S => ScalarExtension4.flatten_scalar_stable S,
    fun S h => ⟨ScalarExtension4.unflatten3 S h, ScalarExtension4.flatten_unflatten S h⟩⟩⟩

end ZeroEstimates.Field
