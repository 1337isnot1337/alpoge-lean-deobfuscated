/- Reading edition
Proves modular identities for relative rank in measured systems, splitting the rank of a
nested pair into contributions from sups and infs with a third subobject.
-/

module

public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubmoduleModel.Sub ι}

theorem rel_eq_rel_sup_add_rel_inf (h : a ≤ A) (B : M.toSubmoduleModel.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  have e1 : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [M.rel_eq_of_inf_eq (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.rel_sup_left A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  have e2 : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_sup_left_comm]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_eq_right.2 (inf_le_inf_right B h), inf_comm, ← inf_assoc, inf_eq_left.2 h]
  rw [M.rel_add le_sup_left hm, e1, e2]

theorem rel_add_rel_eq_rel_sup_add_rel_inf (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_eq_rel_sup_add_rel_inf h B, M.rel_eq_rel_sup_add_rel_inf h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end MeasuredSystem

end AuxiliaryTheory
