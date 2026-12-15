/- Reading edition
Uses a binary form radical bound to show the radical of a product of N terms a + tb is at
least a constant times max(a,b)^(N−2−ε).
-/

module
public import P.Consequences.H.HomogenizedProductsOfLinearShifts

@[expose] public section

noncomputable section

namespace ArithmeticResults

open StatementData

theorem radical_progression_product_lower_bound (hF : BinaryFormRadicalLowerBound) (W N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ s : Finset ℕ, s ⊆ Finset.range W → s.card = N → ∀ a b : ℕ, 0 < a → 0 < b →
      a.Coprime b → c * max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) ≤ (abcRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
  classical
  have key : ∀ s : Finset ℕ, ∃ c > (0 : ℝ), ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      c * max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - ε) ≤ (abcRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
    intro s
    obtain ⟨c, hc, h⟩ := hF _ (separable_map_prod_X_add_C s) ε hε
    refine ⟨c, hc, fun a b ha _ hab => ?_⟩
    have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
      push_cast; rfl
    have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
      Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
    have hHomogNe : homogenizedEval2 (∏ t ∈ s, (Polynomial.X + Polynomial.C (t : ℤ))) a b ≠ 0 := by
      rw [homogenization_prod_X_add_C, hcast]
      exact_mod_cast hpos.ne'
    have hb := h a b hcop hHomogNe
    rw [nat_degree_prod_X_add_C, homogenization_prod_X_add_C, hcast, Int.natAbs_natCast] at hb
    simpa using hb
  choose c hc h using key
  have hmem : ∀ s : Finset ℕ, s ⊆ Finset.range W → s.card = N →
      s ∈ (Finset.range W).powerset.filter (fun s => s.card = N) := fun s hs hcard => by
    simp [Finset.mem_filter, Finset.mem_powerset, hs, hcard]
  rcases ((Finset.range W).powerset.filter (fun s => s.card = N)).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun s hs hcard => ?_⟩
    have hsS := hmem s hs hcard
    simp [hS] at hsS
  · refine ⟨_, (Finset.lt_inf'_iff hS).2 fun s _ => hc s, fun s hs hcard a b ha hb hab => ?_⟩
    have hle : _ ≤ c s := Finset.inf'_le c (hmem s hs hcard)
    have hMaxPowNonneg : 0 ≤ max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) :=
      Real.rpow_nonneg (le_max_of_le_left (Nat.cast_nonneg a)) _
    calc _ ≤ c s * max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) := mul_le_mul_of_nonneg_right hle hMaxPowNonneg
      _ ≤ _ := by rw [← hcard]; exact h s a b ha hb hab

end ArithmeticResults
