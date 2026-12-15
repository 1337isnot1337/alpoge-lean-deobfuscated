/- Reading edition
Constructs a renaming-group element that shifts one modular map by an integer multiple of
the integer lift of a second map while fixing the second map.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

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
