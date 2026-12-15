/- Reading edition
Constructs, for each index i, the linear equivalence permuting coordinates 0 and i, checks
it lies in the congruence group and sends each basis vector to its swapped basis vector.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace ExistsBasisSwap

def basisSwap (p m i : ℕ) : LevelVector p m ≃ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem basis_swap_apply_basis_vector (p m i l : ℕ) : basisSwap p m i (basisVector l) = basisVector (Equiv.swap 0 i l) := by
  simp [basisSwap, basisVector]

theorem basis_swap_mem_auxiliary_generator_input (p m i : ℕ) : basisSwap p m i ∈ LinearGroup p m := by
  show ∀ᶠ n in atTop, basisSwap p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := basis_swap_apply_basis_vector p m i n
  simpa [basisVector, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end ExistsBasisSwap

open ExistsBasisSwap in
theorem exists_swap_generator : ExistsBasisSwap := fun p _ m i =>
  ⟨⟨basisSwap p m i, basis_swap_mem_auxiliary_generator_input p m i⟩, fun l => basis_swap_apply_basis_vector p m i l⟩

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
