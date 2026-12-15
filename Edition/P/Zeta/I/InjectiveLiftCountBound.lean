/- Reading edition
Bounds log of the set size plus box dimension times log N by box dimension times
log(2B+1), using injectivity of the integer lift with coordinates bounded by B.
-/

module
public import P.Zeta.F.FilterGridLiftsAndWindowWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.DimensionReduction2.LiftCount

open ZetaTheory.Filter

theorem log_card_add_mul_log_le_of_injective {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hNonzero : 𝓔.Nonempty)
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (hCoordAbsLe2 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log (2 * B + 1) := by
  have hImageMemBox : ∀ x : weightedSimplex 𝓔 N, gridLiftInt 𝓔 N x ∈ Fintype.piFinset (fun _ : CoordIndex2 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (hCoordAbsLe2 x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (weightedSimplex 𝓔 N)
      ≤ (Fintype.piFinset fun _ : CoordIndex2 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (gridLiftInt 𝓔 N) (by intro x _; exact hImageMemBox x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have hWeightedSimplexCard : Fintype.card (weightedSimplex 𝓔 N) = 𝓔.card * N ^ Fintype.card (CoordIndex2 κ m) := by
    simp [weightedSimplex, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [hWeightedSimplexCard] at hcard
  have hFloorBNonneg : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have hCardMulPowLeBox : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (CoordIndex2 κ m) ≤ (2 * B + 1) ^ Fintype.card (CoordIndex2 κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (CoordIndex2 κ m)
        = ((𝓔.card * N ^ Fintype.card (CoordIndex2 κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (CoordIndex2 κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (CoordIndex2 κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (CoordIndex2 κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast hNonzero.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) hCardMulPowLeBox
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end ZetaTheory.Base.DimensionReduction2.LiftCount
