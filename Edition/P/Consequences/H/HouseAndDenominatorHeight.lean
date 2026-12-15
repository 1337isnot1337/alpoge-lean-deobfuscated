/- Reading edition
Shows every archimedean absolute value, hence the house, of a number field element is at
most its multiplicative height, and finds a positive integer denominator bounded by that
height.
-/

module
public import P.Consequences.C.CrossRatioSmallHeightCover

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Height Finset

private lemma place_le_mulHeight {K : Type} [Field K] [NumberField K] (x : K)
    (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  classical
  have hProdGeOne : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
    one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase univ _ (mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) hProdGeOne
    _ ≤ mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ by positivity)
        (one_le_finprod fun _ ↦ le_max_right _ _)

private lemma house_le_mulHeight {K : Type} [Field K] [NumberField K] (x : K) :
    house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup' univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact place_le_mulHeight x _

theorem house_and_denominator_le_height : HouseAndDenominatorBound := by
  intro K _ _ x
  obtain ⟨D, hD, hle, hint⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨house_le_mulHeight x, D, Nat.pos_of_ne_zero hD, hint, hle⟩

end ArithmeticResults.HyperellipticHeights
