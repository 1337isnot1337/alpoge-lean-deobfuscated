/- Reading edition
Re-exports the realization of a compatible order on a submodule model as the
pullback of inclusion along a homomorphism surjective at every finite level.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions
import P.Auxiliary.C.CompatibleOrderQuotientRealization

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
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := SubmoduleOrderRealization.exists_quotient_realizing_order M c
end SubmoduleModel

end AuxiliaryTheory
