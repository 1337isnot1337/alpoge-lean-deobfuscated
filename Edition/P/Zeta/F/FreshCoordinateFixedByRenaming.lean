/- Reading edition
Proves some index outside any finite set has shifted name avoiding a given finite set, so
a finitely supported renaming fixes that coordinate and every element supported there.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.R.RestrictedCoordinateRenamings
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ExistsFreshFixedCoordinate

theorem exists_doubling_element (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset CoordSlot) :
    ∃ i ∉ L, pairIndex p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => pairIndex p m ι l) ⁻¹' (I : Set CoordSlot)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (ShearSymmetry.digitIndex_injective_iff.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem rename_eq_self_of_disjoint_depends_on {Γ : Type} {h : RenamingGroup} {I J : Finset CoordSlot} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (J : Set CoordSlot)) : rename2 h Z = Z := by
  have symm := (RenamingInvariance.renaming_iff_coord_agreement.1 (ConfigRenaming.renaming_symm hI)).1
  refine funext fun ω => hDataZ fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end ExistsFreshFixedCoordinate

open ExistsFreshFixedCoordinate in
theorem fresh_coordinate_fixed_by_renaming : ExistsFreshFixedCoordinate := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hIndexSpec, hValueNotMem⟩ := exists_doubling_element p m ι L I
  have hd : Disjoint {pairIndex p m ι i} I := Finset.disjoint_singleton_left.2 hValueNotMem
  refine ⟨i, hIndexSpec, rename_eq_self_of_disjoint_depends_on hI hd (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
