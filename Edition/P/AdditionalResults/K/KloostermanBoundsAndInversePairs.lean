/- Reading edition
Bounds Kloosterman sums trivially and for composite moduli with a prime factor, then
combines with Fourier coefficient estimates to give a lower bound on inverse pairs with
prescribed residues.
-/

module
public import P.AdditionalResults.I.InversePairFourierExpansion
public import P.AdditionalResults.F.FourierCoefficientL1Bound
public import P.AdditionalResults.K.KloostermanSumCoprimeFactorization
public import P.AdditionalResults.P.PrimeKloostermanThreeQuarterBound

@[expose] public section

namespace SL2LiftCounting

private lemma norm_kloosterman_le_totient (n : ℕ) [NeZero n] (h k : ZMod n) :
    ‖ZMod.kloostermanSum n h k‖ ≤ n.totient := by
  calc ‖ZMod.kloostermanSum n h k‖
      ≤ ∑ x : (ZMod n)ˣ,
          ‖ZMod.stdAddChar (h * (x : ZMod n) + k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))‖ :=
        norm_sum_le _ _
    _ = n.totient := by
        simp [ZMod.stdAddChar_apply, ZMod.card_units_eq_totient]

private lemma norm_kloosterman_le (n : ℕ) [NeZero n] (h k : ZMod n) :
    ‖ZMod.kloostermanSum n h k‖ ≤ n :=
  (norm_kloosterman_le_totient n h k).trans (by exact_mod_cast Nat.totient_le n)

private lemma kloosterman_zero_zero (n : ℕ) [NeZero n] :
    ZMod.kloostermanSum n 0 0 = n.totient := by
  simp [ZMod.kloostermanSum, ZMod.card_units_eq_totient]

private lemma norm_residueFourierCoeff_mul_divisor_le {p c l : ℕ} [NeZero c] (hpc : p.Coprime c) (hlc : l ∣ c)
    (r : ZMod p) {h : ZMod c} (hh : h ≠ 0) (hlh : l ∣ h.val) :
    ‖residueFourierCoeff p c r h‖ * (2 * l) ≤ 1 := by
  have hu : IsUnit (p : ZMod c) := (ZMod.unitOfCoprime p hpc).isUnit
  have hNonzero : h * (p : ZMod c) ≠ 0 := fun h0 => hh ((hu.mul_left_eq_zero).1 h0)
  have hm : l ∣ (h * (p : ZMod c)).val := by
    rw [ZMod.val_mul]
    exact (Nat.dvd_mod_iff hlc).2 (Dvd.dvd.mul_right hlh _)
  have hm0 : (h * (p : ZMod c)).val ≠ 0 := (ZMod.val_ne_zero _).2 hNonzero
  have hValLt : (h * (p : ZMod c)).val < c := ZMod.val_lt _
  have hlm : l ≤ (h * (p : ZMod c)).val := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm
  have hLLeSub : l ≤ c - (h * (p : ZMod c)).val :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hValLt) (Nat.dvd_sub hlc hm)
  have hLLeMin : (l : ℝ) ≤ ((min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) : ℕ) : ℝ) := by
    exact_mod_cast le_min hlm hLLeSub
  have key := norm_residueFourierCoeff_mul_dist_le r hNonzero
  nlinarith [norm_nonneg (residueFourierCoeff p c r h)]

private lemma norm_kloosterman_le_of_not_dvd {c₁ l : ℕ} [NeZero c₁] [Fact l.Prime]
    (hCoprime34 : c₁.Coprime l) {h k : ZMod (c₁ * l)} (hhk : ¬(l ∣ h.val ∧ l ∣ k.val)) :
    ‖ZMod.kloostermanSum (c₁ * l) h k‖ ≤ c₁ * (2 * (l : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hl : l.Prime := Fact.out
  have : NeZero l := ⟨hl.ne_zero⟩
  have e := ZMod.kloostermanSum_coprime_mul hCoprime34 (h.val : ℤ) (k.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at e
  have hc₁ : (c₁ : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hl.one_lt.ne' ((Nat.coprime_self _).1 (Nat.Coprime.coprime_dvd_left hd hCoprime34))
  have hi : (c₁ : ZMod l)⁻¹ ≠ 0 := inv_ne_zero hc₁
  have hNonzero : (h.val : ZMod l) * (c₁ : ZMod l)⁻¹ ≠ 0 ∨ (k.val : ZMod l) * (c₁ : ZMod l)⁻¹ ≠ 0 := by
    rcases not_and_or.1 hhk with hh | hk
    · exact Or.inl (mul_ne_zero (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hi)
    · exact Or.inr (mul_ne_zero (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hi)
  rw [e, norm_mul]
  exact mul_le_mul (norm_kloosterman_le c₁ _ _) (ZMod.kloosterman_norm_le_three_quarters hNonzero)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem inversePairCount_lower_bound {p c₁ l : ℕ} (hp : p.Prime) (hl : l.Prime) (hc₁ : p ≤ c₁) (hlc : c₁ < l)
    (hpc : p.Coprime (c₁ * l)) (a₀ d₀ : ZMod p) :
    ((c₁ * l).totient : ℝ) * (1 / p - 1 / ((c₁ * l : ℕ) : ℝ)) ^ 2
        - 2 * c₁ * (l : ℝ) ^ ((3 : ℝ) / 4) * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 - (c₁ : ℝ) ^ 3
      ≤ inversePairCount p (c₁ * l) a₀ d₀ := by
  have hp0 : 0 < p := hp.pos
  have hLTwoLe := hl.two_le
  have hCPos : 0 < c₁ := hp0.trans_le hc₁
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero c₁ := ⟨hCPos.ne'⟩
  have : NeZero (c₁ * l) := ⟨Nat.mul_ne_zero hCPos.ne' hl.ne_zero⟩
  have hCoprime34 : c₁.Coprime l :=
    ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => absurd (Nat.le_of_dvd hCPos hd) (by omega)).symm
  set A := residueFourierCoeff p (c₁ * l) a₀ with hA
  set B := residueFourierCoeff p (c₁ * l) d₀ with hB
  set f : ZMod (c₁ * l) × ZMod (c₁ * l) → ℂ :=
    fun x => A x.1 * B x.2 * ZMod.kloostermanSum (c₁ * l) x.1 x.2 with hf
  set P : ZMod (c₁ * l) × ZMod (c₁ * l) → Prop := fun x => l ∣ x.1.val ∧ l ∣ x.2.val with hP
  have h0 : (0 : ZMod (c₁ * l) × ZMod (c₁ * l)) ∈ Finset.univ.filter P := by
    simp [hP]
  have hsplit : (inversePairCount p (c₁ * l) a₀ d₀ : ℝ) = (f 0).re
      + (∑ x ∈ (Finset.univ.filter P).erase 0, f x).re
      + (∑ x ∈ Finset.univ.filter (fun x => ¬P x), f x).re := by
    rw [← Complex.add_re, ← Complex.add_re, Finset.add_sum_erase _ _ h0,
      Finset.sum_filter_add_sum_filter_not, ← Complex.natCast_re, inversePairCount_eq_kloosterman_expansion,
      Fintype.sum_prod_type]
  set δ : ℝ := 1 / p - 1 / ((c₁ * l : ℕ) : ℝ) with hδ
  have hcR : (0 : ℝ) < ((c₁ * l : ℕ) : ℝ) := by positivity
  have hPLeProd : (p : ℝ) ≤ ((c₁ * l : ℕ) : ℝ) := by
    exact_mod_cast hc₁.trans (Nat.le_mul_of_pos_right c₁ hl.pos)
  have hDeltaNonneg : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) hPLeProd)
  have hResidueLower : ∀ r : ZMod p, δ ≤
      (((Finset.range (c₁ * l)).filter fun x : ℕ => (x : ZMod p) = r).card : ℝ) /
        ((c₁ * l : ℕ) : ℝ) := by
    intro r
    have key : ((c₁ * l : ℕ) : ℝ) ≤
        p * ((((Finset.range (c₁ * l)).filter fun x : ℕ => (x : ZMod p) = r).card : ℝ) + 1) := by
      exact_mod_cast le_mul_card_residue_add_one hp0 (c₁ * l) r
    have hInvPLe : 1 / (p : ℝ) ≤
        ((((Finset.range (c₁ * l)).filter fun x : ℕ => (x : ZMod p) = r).card : ℝ) + 1) /
          ((c₁ * l : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hcR]
      linarith
    rw [add_div] at hInvPLe
    rw [hδ]
    linarith
  have hTotientBound : ((c₁ * l).totient : ℝ) * δ ^ 2 ≤ (f 0).re := by
    have e : f 0 = (((((Finset.range (c₁ * l)).filter fun x : ℕ => (x : ZMod p) = a₀).card : ℝ) /
        ((c₁ * l : ℕ) : ℝ) *
        ((((Finset.range (c₁ * l)).filter fun x : ℕ => (x : ZMod p) = d₀).card : ℝ) /
        ((c₁ * l : ℕ) : ℝ)) * ((c₁ * l).totient : ℝ) : ℝ) : ℂ) := by
      simp only [hf, hA, hB, Prod.fst_zero, Prod.snd_zero, residueFourierCoeff_zero, kloosterman_zero_zero]
      push_cast
      ring
    rw [e, Complex.ofReal_re]
    have ha := hResidueLower a₀
    have hd := hResidueLower d₀
    have hφ : (0 : ℝ) ≤ ((c₁ * l).totient : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul ha hd hDeltaNonneg (hDeltaNonneg.trans ha)
    nlinarith
  have hcard : ((Finset.univ.filter P).erase 0).card ≤ c₁ ^ 2 := by
    refine (Finset.card_erase_le).trans ?_
    have hsub : Finset.univ.filter P ⊆ (Finset.range c₁ ×ˢ Finset.range c₁).image
        (fun pairIdx : ℕ × ℕ =>
          (((l * pairIdx.1 : ℕ) : ZMod (c₁ * l)), ((l * pairIdx.2 : ℕ) : ZMod (c₁ * l)))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP] at hx
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hx
      have bound : ∀ (y : ZMod (c₁ * l)) (u : ℕ), y.val = l * u → u < c₁ := fun y u hu =>
        Nat.lt_of_mul_lt_mul_left (a := l) (by rw [← hu, mul_comm l c₁]; exact ZMod.val_lt y)
      rw [Finset.mem_image]
      refine ⟨(s, t), Finset.mem_product.2 ⟨Finset.mem_range.2 (bound _ _ hs),
        Finset.mem_range.2 (bound _ _ ht)⟩, ?_⟩
      simp only [← hs, ← ht, ZMod.natCast_zmod_val]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, sq]
  have hNormLe : ∀ x ∈ (Finset.univ.filter P).erase 0, ‖f x‖ ≤ c₁ := by
    intro x hx
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP] at hx
    have hS : ‖ZMod.kloostermanSum (c₁ * l) x.1 x.2‖ ≤ (c₁ : ℝ) * l := by
      exact_mod_cast norm_kloosterman_le (c₁ * l) x.1 x.2
    have hLDvd : l ∣ c₁ * l := dvd_mul_left l c₁
    have hC1Nonneg : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    simp only [hf, norm_mul]
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx0 (Prod.ext h1 h2)
      have hDPoint := norm_residueFourierCoeff_mul_divisor_le hpc hLDvd d₀ h2 hx.2
      have hA1 := norm_residueFourierCoeff_le_one p (c₁ * l) a₀ x.1
      calc ‖A x.1‖ * ‖B x.2‖ * ‖ZMod.kloostermanSum (c₁ * l) x.1 x.2‖
          ≤ 1 * ‖B x.2‖ * ((c₁ : ℝ) * l) := by gcongr
        _ = (‖B x.2‖ * (2 * l)) * c₁ / 2 := by ring
        _ ≤ 1 * c₁ / 2 := by gcongr
        _ ≤ c₁ := by linarith
    · have hA2 := norm_residueFourierCoeff_mul_divisor_le hpc hLDvd a₀ h1 hx.1
      have hB1 := norm_residueFourierCoeff_le_one p (c₁ * l) d₀ x.2
      calc ‖A x.1‖ * ‖B x.2‖ * ‖ZMod.kloostermanSum (c₁ * l) x.1 x.2‖
          ≤ ‖A x.1‖ * 1 * ((c₁ : ℝ) * l) := by gcongr
        _ = (‖A x.1‖ * (2 * l)) * c₁ / 2 := by ring
        _ ≤ 1 * c₁ / 2 := by gcongr
        _ ≤ c₁ := by linarith
  have hErasedSumNormLe : ‖∑ x ∈ (Finset.univ.filter P).erase 0, f x‖ ≤ (c₁ : ℝ) ^ 3 := by
    calc ‖∑ x ∈ (Finset.univ.filter P).erase 0, f x‖
        ≤ ∑ x ∈ (Finset.univ.filter P).erase 0, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ.filter P).erase 0, (c₁ : ℝ) := Finset.sum_le_sum hNormLe
      _ = (((Finset.univ.filter P).erase 0).card : ℝ) * c₁ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c₁ ^ 2 : ℕ) : ℝ) * c₁ := by gcongr
      _ = (c₁ : ℝ) ^ 3 := by push_cast; ring
  set K : ℝ := c₁ * (2 * (l : ℝ) ^ ((3 : ℝ) / 4)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hFourierSumA := sum_norm_residueFourierCoeff_le_log hpc a₀
  have hFourierSumD := sum_norm_residueFourierCoeff_le_log hpc d₀
  have hSumANonneg : 0 ≤ ∑ h : ZMod (c₁ * l), ‖A h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSumBNonneg : 0 ≤ ∑ k : ZMod (c₁ * l), ‖B k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcop : ‖∑ x ∈ Finset.univ.filter (fun x => ¬P x), f x‖
      ≤ K * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 := by
    calc ‖∑ x ∈ Finset.univ.filter (fun x => ¬P x), f x‖
        ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬P x), ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬P x), K * (‖A x.1‖ * ‖B x.2‖) := by
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP] at hx
        have := norm_kloosterman_le_of_not_dvd hCoprime34 hx
        simp only [hf, norm_mul]
        calc ‖A x.1‖ * ‖B x.2‖ * ‖ZMod.kloostermanSum (c₁ * l) x.1 x.2‖
            ≤ ‖A x.1‖ * ‖B x.2‖ * K := by gcongr
          _ = K * (‖A x.1‖ * ‖B x.2‖) := by ring
      _ ≤ ∑ x : ZMod (c₁ * l) × ZMod (c₁ * l), K * (‖A x.1‖ * ‖B x.2‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
      _ = K * ((∑ h : ZMod (c₁ * l), ‖A h‖) * (∑ k : ZMod (c₁ * l), ‖B k‖)) := by
        rw [← Finset.mul_sum, Finset.sum_mul_sum]
        congr 1
        exact Fintype.sum_prod_type _
      _ ≤ K * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 := by
        rw [sq]
        gcongr
  have hErasedSumReLe := Complex.abs_re_le_norm (∑ x ∈ (Finset.univ.filter P).erase 0, f x)
  have hComplementSumReLe := Complex.abs_re_le_norm (∑ x ∈ Finset.univ.filter (fun x => ¬P x), f x)
  rw [hsplit]
  have e : 2 * c₁ * (l : ℝ) ^ ((3 : ℝ) / 4) * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2
      = K * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 := by rw [hK]; ring
  rw [e]
  linarith [neg_abs_le (∑ x ∈ (Finset.univ.filter P).erase 0, f x).re,
    neg_abs_le (∑ x ∈ Finset.univ.filter (fun x => ¬P x), f x).re]

end SL2LiftCounting
