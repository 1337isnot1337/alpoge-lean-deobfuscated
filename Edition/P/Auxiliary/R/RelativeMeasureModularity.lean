/- Reading edition
For a ≤ A and b ≤ B in a MeasuredSystem, splits M.rel A a over join and meet with B
and deduces M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b).
-/

module

public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubmoduleModel.Sub ι}

theorem rel_eq_rel_sup_add_rel_inf (h : a ≤ A) (B : M.toSubmoduleModel.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁ : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.rel_inf_right, ← M.rel_sup_left, ← sup_assoc, sup_eq_left.2 h]
  have h₂ : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_sup_left_comm]
    exact M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]

theorem rel_add_rel_eq_rel_sup_add_rel_inf (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_eq_rel_sup_add_rel_inf h B, M.rel_eq_rel_sup_add_rel_inf h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    add_add_add_comm]
end MeasuredSystem

end AuxiliaryTheory
