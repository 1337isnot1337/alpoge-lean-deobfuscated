/- Reading edition
Shows that equal sums of two positive powers yield four signed terms with no vanishing
proper subsum when the first base differs from both opposing bases.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace EqualPowerSumsNoVanishingSubsum

theorem no_vanishing_subsum_of_equal_sums {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (hDep2 : a ≠ d) (h : a + b = c + d) :
    ArithmeticResults.NoVanishingSubsum ![a, b, -c, -d] := by
  intro s hNonzero hs
  obtain ⟨x, hx⟩ := hNonzero
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! imported_bound_spec
    exact hs (Finset.eq_univ_of_forall imported_bound_spec)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have hBounds2 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at hBounds2 hout ⊢ <;> omega

end EqualPowerSumsNoVanishingSubsum

open EqualPowerSumsNoVanishingSubsum in
theorem no_vanishing_subsum_of_power_sums : EqualPowerSumsNoVanishingSubsum := by
  intro N A B A' B' hN hA hB hA' hB' hAPrime hAB' heq
  have hNBound : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective hNBound
  refine no_vanishing_subsum_of_equal_sums (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact hAPrime (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
