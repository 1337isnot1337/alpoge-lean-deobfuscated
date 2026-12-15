/- Reading edition
Derives approximation of Witt coordinate vectors by supported Teichmüller words from
Teichmüller expansions, writing each single-entry vector as a scalar multiple of a basis
vector.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Zeta.T.TeichmullerDigitsGiveWordsProof
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace SupportedWordsOfTeichmullerExpansion

theorem single_eq_smul_basis_vector {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : LevelVector p m) = a • basisVector k := by
  simp [basisVector, Finsupp.smul_single]

end SupportedWordsOfTeichmullerExpansion

open WordApproximationOfTeichmullerDigits SupportedWordsOfTeichmullerExpansion in
theorem supported_word_approximation_of_digits : SupportedWordsOfTeichmullerExpansion := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => coordinateDigitWord2 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, coordinateDigitWord2, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, single_eq_smul_basis_vector l _⟩
  · intro l
    rw [teichmuller_word_sum_flat_map, Finset.sum_map_toList w.support fun i => wordSum (coordinateDigitWord2 (m := m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_coordinate_digit_word _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
