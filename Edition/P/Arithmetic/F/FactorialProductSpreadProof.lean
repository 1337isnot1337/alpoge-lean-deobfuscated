/- Reading edition
Proves that factor sets with product n! contain only positive entries and, by rewriting
tightly clustered sets as shifted products, shows such sets must contain two elements more
than m apart.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements

public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open scoped Nat

namespace FactorialProductSpreadFromBound

theorem exists_shifted_prod_of_bounded_diameter (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (hPairwiseGapBound : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have hNonempty : s.Nonempty := Finset.card_pos.1 (by omega)
  have hMinLe : ∀ a ∈ s, s.min' hNonempty ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' hNonempty) (s : Set ℕ) := by
    intro a ha b hb hab
    have := hMinLe a ha
    have := hMinLe b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' hNonempty), ?_, Finset.card_image_of_injOn hinj,
    s.min' hNonempty, s.min'_mem hNonempty, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := hPairwiseGapBound _ (s.min'_mem hNonempty) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (hMinLe a ha)

theorem factorial_factor_pos (s : Finset ℕ) (n : ℕ) (hProductSqBound : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have hProdZero : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [hProductSqBound] at hProdZero
  exact (Nat.factorial_pos n).ne' hProdZero

end FactorialProductSpreadFromBound

open FactorialProductSpreadFromBound in
theorem factorial_product_spread_proof : FactorialProductSpreadFromBound := by
  intro K hK m n hn s hs hProductSqBound
  by_contra hPairwiseGapBound2
  push Not at hPairwiseGapBound2
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := exists_shifted_prod_of_bounded_diameter m s hs fun a ha b hb => hPairwiseGapBound2 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (factorial_factor_pos s n hProductSqBound hx) (hD.trans hProductSqBound)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => factorialProductBound2 m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold factorialSpacingThreshold at hn
  omega

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
