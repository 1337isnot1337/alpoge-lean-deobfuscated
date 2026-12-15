/- Reading edition
Shows that a compatible preorder on a submodule system is realized by a surjective
homomorphism into another system whose order reflects the preorder.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.D.DerivableSubstitutionOrderRealization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R]
theorem exists_quotient_realizing_order (M : SubmoduleModel.{u} R) (c : M.CompatibleOrder) : ∃ (N : SubmoduleModel.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ModuleTheory.exists_quotient_realizing_order M c
end SubmoduleModel

end AuxiliaryTheory
