/- Reading edition
Shows that a renaming fixes any function depending only on indices disjoint from its moved
set, and deduces that some fresh coordinate outside a finite set is fixed together with
its supported elements.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace FreshCoordinateFixedByRenaming

theorem exists_doubling_element (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset CoordSlot) :
    ∃ i ∉ L, pairIndex p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => pairIndex p m ι l) ⁻¹' (I : Set CoordSlot)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (ShearSymmetry.digitIndex_injective_iff.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem rename_eq_self_of_disjoint {Γ : Type} {h : RenamingGroup} {I J : Finset CoordSlot} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (J : Set CoordSlot)) : rename2 h Z = Z := by
  have symm := (RenamingInvariance.renaming_iff_coord_agreement.1 (ConfigRenaming.renaming_symm hI)).1
  refine funext fun ω => hDataZ fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end FreshCoordinateFixedByRenaming

open FreshCoordinateFixedByRenaming in
theorem exists_fixed_fresh_coordinate : FreshCoordinateFixedByRenaming := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hIndexSpec, hValueNotMem⟩ := exists_doubling_element p m ι L I
  have hd : Disjoint {pairIndex p m ι i} I := Finset.disjoint_singleton_left.2 hValueNotMem
  refine ⟨i, hIndexSpec, rename_eq_self_of_disjoint hI hd (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
