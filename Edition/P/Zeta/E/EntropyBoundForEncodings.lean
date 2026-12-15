/- Reading edition
Bounds the entropy of a nondegenerate configuration over encoded points by κ(m+1)·log(3R)
when the encoding is injective with values bounded by R ≥ 1.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.EntropyEstimate

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem entropy_le_log_three_bound {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 : ℝ} (h1 : 1 ≤ radius9) (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (X : SampleDomain → weightedSimplex 𝓔 N) (hX : Uniform2 X) :
    H X ≤ κ * (m + 1) * Real.log (3 * radius9) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊radius9⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have hFloorLe : (F : ℝ) ≤ radius9 := Int.floor_le radius9
  have hmem : ∀ x α, gridLiftInt 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-gridLiftInt 𝓔 N x α : ℤ) : ℝ) ≤ radius9 := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : weightedSimplex 𝓔 N → (CoordIndex2 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨gridLiftInt 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have hIccCardInt : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have hFunctionCard : Fintype.card (CoordIndex2 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hIntervalCard : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast hIccCardInt
  have hCardLePow : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (3 * radius9) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq hFunctionCard)
    refine h1.trans ?_
    rw [hIntervalCard]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * radius9 := by linarith
  have hLogThreeRNonneg : 0 ≤ Real.log (3 * radius9) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (weightedSimplex 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) hCardLePow
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end ZetaTheory.Filter.EntropyEstimate
