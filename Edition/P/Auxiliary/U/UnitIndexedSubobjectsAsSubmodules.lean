/- Reading edition
Maps M.Sub Unit into Submodule R M.W via toSubmodule2, preserving and reflecting
order, and characterizes membership for infima, suprema, top, bottom, matrix
images A.map t, and endomorphism pushforwards and pullbacks.
-/

module

public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def toSubmodule2 (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem mem_iff_mem_toSubmodule {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.toSubmodule2 := Iff.rfl
theorem toSubmodule_mono (h : U ≤ V) : U.toSubmodule2 ≤ V.toSubmodule2 := fun _ hw => h hw
theorem le_of_toSubmodule_le (h : ∀ w ∈ U.toSubmodule2, w ∈ V.toSubmodule2) : U ≤ V := fun x hx => h (x ()) hx
theorem mem_inf_toSubmodule : w ∈ (U ⊓ V).toSubmodule2 ↔ w ∈ U.toSubmodule2 ∧ w ∈ V.toSubmodule2 := Iff.rfl
theorem mem_sup_toSubmodule : w ∈ (U ⊔ V).toSubmodule2 ↔ ∃ a ∈ U.toSubmodule2, ∃ b ∈ V.toSubmodule2, a + b = w :=
  mem_sup2.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem mem_sup_toSubmodule_iff_sub : w ∈ (U ⊔ V).toSubmodule2 ↔ ∃ a ∈ U.toSubmodule2, w - a ∈ V.toSubmodule2 :=
  mem_sup_toSubmodule.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem mem_top_toSubmodule (w : M.W) : w ∈ (⊤ : M.Sub Unit).toSubmodule2 := trivial
theorem mem_bot_toSubmodule_iff : w ∈ (⊥ : M.Sub Unit).toSubmodule2 ↔ w = 0 :=
  mem_bot2.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem mem_map_toSubmodule {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).toSubmodule2 ↔ ∃ x ∈ A.1, matrixAction M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem mem_pushforward_toSubmodule {f : M.endomorphismAlgebra} : w ∈ (U.mapEnd f).toSubmodule2 ↔ ∃ v ∈ U.toSubmodule2, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, hV, e⟩ => ⟨fun _ => v, hV, funext fun _ => e⟩⟩
theorem mem_pullback_toSubmodule {f : M.endomorphismAlgebra} : w ∈ (U.comapEnd f).toSubmodule2 ↔ f.1 w ∈ U.toSubmodule2 := Iff.rfl
end Sub
end SubmoduleModel

end AuxiliaryTheory
