/- Reading edition
Shows that for a nondegenerate pair of coordinate maps X and Y, some renaming fixes Y and
sends X to X shifted by −v times the integer lift of Y.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem exists_renaming_shear_of_nondegenerate {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : SampleDomain → ZMod q₀} {Y : SampleDomain → ZMod q'}
    (h : Uniform2 (pair2 X Y)) (v : ℤ) :
    ∃ g : RenamingGroup, rename2 g X = shift2 X (fun o => -v * lift2 Y o) ∧ rename2 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨g, hg, hgSpec⟩ := exists_renaming_conditional_perm hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, hgSpec⟩
  rw [hg]
  funext o
  simp [shift2, lift2]

end ZeroEstimates
