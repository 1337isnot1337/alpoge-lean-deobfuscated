/- Reading edition
Associates a submodule to each single-coordinate subspace and characterizes membership in
its meets, joins, top, bottom, images under matrices and endomorphism images or preimages.
-/

module

public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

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

private theorem mem_toSubmodule_iff_const_mem : w ∈ U.toSubmodule2 ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem mem_iff_apply_mem_to_submodule {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.toSubmodule2 := Iff.rfl

theorem toSubmodule_mono (h : U ≤ V) : U.toSubmodule2 ≤ V.toSubmodule2 := fun _ hw => Sub.le_iff_pointwise.mp h hw

theorem le_of_toSubmodule_le (h : ∀ w ∈ U.toSubmodule2, w ∈ V.toSubmodule2) : U ≤ V :=
  Sub.le_iff_pointwise.mpr fun _ hx => mem_iff_apply_mem_to_submodule.mpr (h _ (mem_iff_apply_mem_to_submodule.mp hx))

theorem mem_inf_toSubmodule : w ∈ (U ⊓ V).toSubmodule2 ↔ w ∈ U.toSubmodule2 ∧ w ∈ V.toSubmodule2 := by
  rw [mem_toSubmodule_iff_const_mem, Sub.val_inf, Submodule.mem_inf]; rfl

theorem mem_sup_toSubmodule : w ∈ (U ⊔ V).toSubmodule2 ↔ ∃ a ∈ U.toSubmodule2, ∃ b ∈ V.toSubmodule2, a + b = w := by
  rw [mem_toSubmodule_iff_const_mem, Sub.val_sup, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem mem_sup_toSubmodule_iff_sub : w ∈ (U ⊔ V).toSubmodule2 ↔ ∃ a ∈ U.toSubmodule2, w - a ∈ V.toSubmodule2 := by
  simp [mem_sup_toSubmodule, ← eq_sub_iff_add_eq']

theorem mem_top_toSubmodule (w : M.W) : w ∈ (⊤ : M.Sub Unit).toSubmodule2 := by
  simp [mem_toSubmodule_iff_const_mem]

theorem mem_bot_toSubmodule_iff : w ∈ (⊥ : M.Sub Unit).toSubmodule2 ↔ w = 0 := by
  simp [mem_toSubmodule_iff_const_mem, funext_iff]

theorem mem_map_toSubmodule {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).toSubmodule2 ↔ ∃ x ∈ A.1, act2 M.W t x () = w := by
  simp [mem_toSubmodule_iff_const_mem, funext_iff, Unique.forall_iff]

theorem mem_pushforward_toSubmodule {f : M.endomorphismAlgebra} : w ∈ (U.mapEnd f).toSubmodule2 ↔ ∃ v ∈ U.toSubmodule2, f.1 v = w := by
  rw [mem_toSubmodule_iff_const_mem, Sub.mem_mapEnd]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, hVMem, e⟩ => ⟨_, hVMem, funext fun _ => e⟩⟩

theorem mem_pullback_toSubmodule {f : M.endomorphismAlgebra} : w ∈ (U.comapEnd f).toSubmodule2 ↔ f.1 w ∈ U.toSubmodule2 := Iff.rfl
end Sub
end SubmoduleModel

end AuxiliaryTheory
