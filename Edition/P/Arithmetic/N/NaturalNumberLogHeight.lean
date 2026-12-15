/- Reading edition
Shows that a positive natural number n in a number field F has logarithmic height
[F:ℚ]·log n, since finite places contribute nothing and infinite places sum to the degree
times log n.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField Real Module

private theorem finitePlace_natCast_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := fun x : F => w x) (by simp) (by simp)
    (fun x y => w.add_le x y)

private theorem finite_places_log_plus_natCast_zero {F : Type} [Field F] [NumberField F] (n : ℕ) :
    ∑ᶠ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun w => (posLog_eq_zero_iff _).mpr ?_
  rw [abs_of_nonneg (apply_nonneg w _)]
  exact finitePlace_natCast_le_one w n

private theorem infinite_places_log_plus_natCast {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w (n : F)) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  simp_rw [InfinitePlace.map_natCast, posLog_eq_log h1, ← Finset.sum_mul]
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]

theorem logHeight_natCast_eq : NatCastLogHeightFormula := by
  intro F _ _ n hn
  rw [NumberField.logHeight₁_eq, infinite_places_log_plus_natCast hn,
    finite_places_log_plus_natCast_zero, add_zero]

end ArithmeticCore.ProjectiveVanishingOrders
