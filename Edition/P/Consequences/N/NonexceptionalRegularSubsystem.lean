/- Reading edition
Iterates coordinate elimination at most as many times as there are initial free
coordinates to obtain a nonexceptional regular subsystem with controlled polynomial
bounds.
-/

module
public import P.Consequences.R.RegularSystemCoordinateElimination

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2.Vojta

open MvPolynomial ArithmeticCore.V.Vojta

private theorem regular_reduction_induction {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → IsRegularSystemAt T ρ x → (∀ i ∉ T, Bounded2 ((eliminationStep w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        IsRegularSystemAt T ρ x ∧ (∀ i ∉ T, Bounded2 ((eliminationStep w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional2 (w ((eliminationStep w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional2 (w ((eliminationStep w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := erase_of_regular_and_exceptional hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional2 (w ((eliminationStep w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', hRhoBound2⟩ := erase_of_regular_and_exceptional hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [hRhoBound2 i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem exists_nonexceptional_regular_system {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : IsRegularSystemAt T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, Bounded2 m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      IsRegularSystemAt T ρ x ∧ (∀ i ∉ T, Bounded2 ((eliminationStep w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional2 (w ((eliminationStep w)^[j] m₀)) fun t : T => x t :=
  regular_reduction_induction w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end ArithmeticResults.GeneratedCotangent2.Vojta
