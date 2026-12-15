/- Reading edition
Bounds the number of solutions of ax + by = w by strong induction, showing w + 1 ≤
ab·(count + 1) for coprime positive a and b.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData

private theorem lattice_count_succ_le_shift (a b v : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    weightedExponentPairCount a b v + 1 ≤ weightedExponentPairCount a b (v + a * b) := by
  obtain ⟨k, hkLt2, hka, hKindsBound⟩ : ∃ k, k < a * b ∧ k ≡ 0 [MOD a] ∧ k ≡ v [MOD b] :=
    ⟨_, Nat.chineseRemainder_lt_mul hab 0 v ha.ne' hb.ne', (Nat.chineseRemainder hab 0 v).2⟩
  have hKModA : k % a = 0 := by simpa [Nat.ModEq] using hka
  have hKModB : k % b = v % b := hKindsBound
  obtain ⟨i0, hiBound3⟩ : ∃ i0, a * i0 = k := ⟨k / a, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hKModA)⟩
  obtain ⟨hInvJNonneg, hj0⟩ : b ∣ v + a * b - k :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.add_mul_mod_self_right]; exact hKModB.symm))
  have hib : i0 < b := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul (le_refl a) hc
    omega
  have hb1 : b ≤ a * b := by nlinarith
  have hj1 : hInvJNonneg ≤ b * hInvJNonneg := by nlinarith
  let S : ℕ → Finset (ℕ × ℕ) := fun w =>
    (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w
  show (S v).card + 1 ≤ (S (v + a * b)).card
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro q r h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hsub : (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) ⊆ S (v + a * b) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr ⊢
    have e1 : a * (r.1 + b) = a * r.1 + a * b := mul_add _ _ _
    have e2 : r.1 ≤ a * r.1 := by nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnew : (i0, hInvJNonneg) ∈ S (v + a * b) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnot : (i0, hInvJNonneg) ∉ (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨r, _, hr⟩ := h
    have := congrArg Prod.fst hr
    simp only at this
    omega
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨(i0, hInvJNonneg), hnew, hnot⟩)
  rw [Finset.card_image_of_injective _ hinj] at hlt
  exact hlt

theorem lattice_point_count_lower_bound : WeightedMonomialCountLowerBound := by
  intro a b w ha hb hab
  refine Nat.strong_induction_on w ?_
  intro w ih
  have e0 : a * b * (weightedExponentPairCount a b w + 1) = a * b * weightedExponentPairCount a b w + a * b := by ring
  by_cases hw : w < a * b
  · omega
  · push_neg at hw
    obtain ⟨v, rfl⟩ : ∃ v, w = v + a * b := ⟨w - a * b, by omega⟩
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h1 := ih v (by omega)
    have h2 := lattice_count_succ_le_shift a b v ha hb hab
    have h3 : a * b * (weightedExponentPairCount a b v + 1 + 1) ≤ a * b * (weightedExponentPairCount a b (v + a * b) + 1) :=
      Nat.mul_le_mul (le_refl _) (by omega)
    have h4 : a * b * (weightedExponentPairCount a b v + 1 + 1) = a * b * (weightedExponentPairCount a b v + 1) + a * b := by ring
    omega

end ArithmeticCore.Roth2.MonicPolynomialData
