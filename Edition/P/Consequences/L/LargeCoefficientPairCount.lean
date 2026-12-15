/- Reading edition
Places minimal pairs with bounded height and |A|³ exceeding X² inside the counting region
and deduces a count bound for such pairs from the supplied region estimate.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Real

private theorem mem_region_of_large_A {A B : ℤ} {X : ℝ} (hReductionBound : IsMinimalPair A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : discriminantForm A B ≠ 0)
    (hN : (conductorAwayFromTwoThree A B : ℝ) ≤ X) (hIneq2 : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    IsLargeHeightConductorPair X (X ^ 2) A B := by
  refine ⟨hReductionBound, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ hIneq2.le
    _ ≤ coefficientHeight A B := by exact_mod_cast le_max_left _ _

theorem large_coefficient_count_bound : LargeACountFromAxisAndTailBounds := by
  intro hProj7 C hC n X hX S hS
  have hXZero : 0 < X := zero_lt_one.trans_le hX
  have hNonneg : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hZeroSlice := hProj7 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have hCardBound14 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact mem_region_of_large_A (hS q hq).1 (hNonneg q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have hPowBound8 : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hPowEq13 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul hXZero.le, ← rpow_add hXZero]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (zeroCoefficientCountConstant n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add hZeroSlice (hPowEq13 ▸ hCardBound14)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end ArithmeticResults.ConductorCount2
