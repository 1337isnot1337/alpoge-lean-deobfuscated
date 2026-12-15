/- Reading edition
Shows Teichmüller word sums are additive and single-coordinate digit words realize
truncated digit expansions, then deduces that vectors vanishing at zero are approximated
modulo p^(m+1) by words.
-/

module

public import P.Zeta.T.TeichmullerDigitsGiveWordApprox
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace WordApproximationOfTeichmullerDigits

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem teichmuller_word_sum_append2 (u v : List (LevelVector p m × PrimeFieldClosure p)) : wordSum (u ++ v) = wordSum u + wordSum v := by
  simp [wordSum, List.map_append, List.sum_append]

theorem teichmuller_word_sum_flat_map {ι : Type} (L : List ι) (f : ι → List (LevelVector p m × PrimeFieldClosure p)) :
    wordSum (L.flatMap f) = (L.map fun i => wordSum (f i)).sum := by
  induction L with
  | nil => simp [wordSum]
  | cons a L ih => simp [List.flatMap_cons, teichmuller_word_sum_append2, ih]

theorem lift_level_vector_single_pow (l c : ℕ) (hc : c < m + 1) :
    liftLevelVector (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : LevelVector p m) = Finsupp.single l ((p : WittRing2 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold liftLevelVector
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def coordinateDigitWord2 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) : List (LevelVector p m × PrimeFieldClosure p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem teichmuller_word_sum_coordinate_digit_word (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) (hn : n ≤ m + 1) :
    wordSum (coordinateDigitWord2 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : WittRing2 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [coordinateDigitWord2, wordSum]
  | succ n ih =>
    have hlast := lift_level_vector_single_pow (p := p) (m := m) l n (by omega)
    rw [coordinateDigitWord2, List.range_succ, List.map_append, teichmuller_word_sum_append2, ← coordinateDigitWord2, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end WordApproximationOfTeichmullerDigits

open WordApproximationOfTeichmullerDigits in
theorem word_approximation_away_from_origin_of_digits : WordApproximationOfTeichmullerDigits := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => coordinateDigitWord2 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, coordinateDigitWord2, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hLNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hLNeZero]
  · intro l
    rw [teichmuller_word_sum_flat_map, Finset.sum_map_toList w.support fun i => wordSum (coordinateDigitWord2 (m := m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_coordinate_digit_word _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
