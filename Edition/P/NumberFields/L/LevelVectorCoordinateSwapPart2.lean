/- Reading edition
Constructs a linear equivalence exchanging coordinates zero and i and proves that it fixes
all sufficiently late basis vectors.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace SwapGeneratorExists

def swapCoordEquiv (p m i : ℕ) : LevelVector p m ≃ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swapCoordEquiv_basisVector (p m i l : ℕ) : swapCoordEquiv p m i (basisVector l) = basisVector (Equiv.swap 0 i l) := by
  simp [swapCoordEquiv, basisVector]

theorem swapCoordEquiv_mem (p m i : ℕ) : swapCoordEquiv p m i ∈ LinearGroup p m := by
  show ∀ᶠ n in atTop, swapCoordEquiv p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swapCoordEquiv_basisVector p m i n
  simpa [basisVector, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end SwapGeneratorExists

open SwapGeneratorExists in
theorem swap_generator_exists : SwapGeneratorExists := fun p _ m i =>
  ⟨⟨swapCoordEquiv p m i, swapCoordEquiv_mem p m i⟩, fun l => swapCoordEquiv_basisVector p m i l⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
