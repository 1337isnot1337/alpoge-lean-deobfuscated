/- Reading edition
Defines unit 2×2 matrices indexed by projective points over ℤ/p and shows their rows
produce the projective and companion forms, including after digit extraction.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.P.PencilCombinationSums
public import P.AuxiliaryBounds.P.PencilLiftMonotonicityAndShears
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ProjectiveLayers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime]

def projectiveMatrix2 (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem projectiveMatrix_isUnit (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (projectiveMatrix2 n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [projectiveMatrix2, Matrix.det_fin_two_of]
  | coe s => simp [projectiveMatrix2, Matrix.det_fin_two_of]

theorem projectiveMatrix_row0_apply {n : ℕ} (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ratio_scalar_descends (projectiveMatrix2 n v 0) ![E₁, E₂] = projectiveForm E₁ E₂ v := by
  rw [LinearCombinations.linear_combination_fin_two]
  cases v with
  | infty => funext ω; simp [projectiveMatrix2, projectiveForm]
  | coe s => funext ω; simp [projectiveMatrix2, projectiveForm]

theorem projectiveMatrix_row1_apply {n : ℕ} (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ratio_scalar_descends (projectiveMatrix2 n v 1) ![E₁, E₂] = projectiveCompanion E₁ E₂ v := by
  rw [LinearCombinations.linear_combination_fin_two]
  cases v with
  | infty => funext ω; simp [projectiveMatrix2, projectiveCompanion]
  | coe s => funext ω; simp [projectiveMatrix2, projectiveCompanion]

theorem slot_compression_zero_one3 {n : ℕ} (hn : 1 ≤ n) : slotCompression p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [slotCompression, ZMod.val_one]

theorem slotCompression_zero_natCast {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : slotCompression p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold slotCompression
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem slot_compression_zero_zero2 {n : ℕ} : slotCompression p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [slotCompression]

theorem slotCompression_zero_cast {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : slotCompression p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact slotCompression_zero_natCast hn s

theorem digitLinearCombination_row0 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    digitLinearCombination i (projectiveMatrix2 n v 0) ![E₁, E₂] = projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix2, projectiveForm, Fin.sum_univ_two, slot_compression_zero_one3 hn, slotCompression_zero_cast hn, slot_compression_zero_zero2]
  | coe s => simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix2, projectiveForm, Fin.sum_univ_two, slot_compression_zero_one3 hn, slotCompression_zero_cast hn, slot_compression_zero_zero2]

theorem digitLinearCombination_row1 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    digitLinearCombination i (projectiveMatrix2 n v 1) ![E₁, E₂] = projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix2, projectiveCompanion, Fin.sum_univ_two, slot_compression_zero_one3 hn, slotCompression_zero_cast hn, slot_compression_zero_zero2]
  | coe s => simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix2, projectiveCompanion, Fin.sum_univ_two, slot_compression_zero_one3 hn, slotCompression_zero_cast hn, slot_compression_zero_zero2]

end ZeroEstimates.Cone.ProjectiveLayers
