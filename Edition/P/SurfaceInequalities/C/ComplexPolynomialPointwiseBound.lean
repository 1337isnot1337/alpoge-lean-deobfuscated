/- Reading edition
Bounds Taylor coefficients by the cone metric and compares products of maxima to prove a
pointwise bound for complex polynomials vanishing at a branch point with controlled local
metrics.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem taylor_coeff_mul_pow_le_metric (p : ℂ[X]) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖(taylor c p).coeff j‖ * ρ ^ j ≤ taylorGaussNorm (fun z : ℂ => ‖z‖) p c ρ := by
  show ‖(taylor c p).coeff j‖ * ρ ^ j ≤ ⨆ k, ‖(taylor c p).coeff k‖ * ρ ^ k
  refine le_ciSup (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k) ?_ j
  refine ⟨∑ k ∈ Finset.range ((taylor c p).natDegree + 1), ‖(taylor c p).coeff k‖ * ρ ^ k, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ (taylor c p).natDegree
  · exact Finset.single_le_sum (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => by positivity

theorem prod_max_scale_le {ι : Type*} (S : Finset ι) (d : ι → ℝ) {d0 ρ : ℝ} (hDetNe51 : 0 < d0)
    (hρ : 0 ≤ ρ) (hP : ∀ l ∈ S, d l ≤ ρ → d l ≤ d0) (hLarge13 : ∀ l ∈ S, ¬ d l ≤ ρ → d0 ≤ d l) :
    (∏ l ∈ S, max d0 (d l)) * (ρ / d0) ^ (S.filter fun l => d l ≤ ρ).card ≤
      ∏ l ∈ S, max ρ (d l) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l _
    have h0 : 0 ≤ max d0 (d l) := le_max_of_le_left hDetNe51.le
    split_ifs
    · exact mul_nonneg h0 (div_nonneg hρ hDetNe51.le)
    · rw [mul_one]; exact h0
  · intro l hl
    split_ifs with h
    · rw [max_eq_left (hP l hl h), mul_div_cancel₀ _ hDetNe51.ne']
      exact le_max_left _ _
    · rw [mul_one, max_eq_right (hLarge13 l hl h)]
      exact le_max_right _ _

theorem pointwise_bound_from_branch_metric {ι : Type*} (S : Finset ι) (d : ι → ℝ) (m j : ℕ) {c A r R ρ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ l ∈ S, r ≤ d l ∧ d l ≤ R) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hj : 1 ≤ j) (hjLe11 : j ≤ (S.card - 1) * m)
    (hPointBound14 : ∀ idx36 ∈ S, c * d idx36 ^ j ≤ A * (∏ l ∈ S, max (d idx36) (d l)) ^ m) :
    c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (S.filter fun l => d l ≤ ρ).card = n := ⟨_, rfl⟩
  have hPi : 0 ≤ (∏ l ∈ S, max ρ (d l)) ^ m :=
    pow_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hρ.le) m
  have core : ∀ idx36 ∈ S, (∀ l ∈ S, d l ≤ ρ → d l ≤ d idx36) → (∀ l ∈ S, ¬ d l ≤ ρ → d idx36 ≤ d l) →
      c * d idx36 ^ j * (ρ / d idx36) ^ (m * n) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
    intro idx36 hMemFilter8 hP hLarge13
    have hDetNe51 : 0 < d idx36 := hr.trans_le (hd idx36 hMemFilter8).1
    have key := prod_max_scale_le S d hDetNe51 hρ.le hP hLarge13
    rw [hn] at key
    have h1 : 0 ≤ (ρ / d idx36) ^ (m * n) := by positivity
    calc c * d idx36 ^ j * (ρ / d idx36) ^ (m * n)
        ≤ A * (∏ l ∈ S, max (d idx36) (d l)) ^ m * (ρ / d idx36) ^ (m * n) :=
          mul_le_mul_of_nonneg_right (hPointBound14 idx36 hMemFilter8) h1
      _ = A * ((∏ l ∈ S, max (d idx36) (d l)) * (ρ / d idx36) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm n m, mul_assoc]
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply pow_le_pow_left₀ _ key
          exact mul_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hDetNe51.le)
            (by positivity)
  have hsplit : ∀ idx36 : ι, d idx36 ≠ 0 → ρ ^ j = d idx36 ^ j * (ρ / d idx36) ^ j := fun idx36 h => by
    rw [← mul_pow, mul_div_cancel₀ _ h]
  have hcard : 1 ≤ (S.card - 1) * m := hj.trans hjLe11
  have hExistsGtRho : m * n ≤ j → ∃ l ∈ S, ρ < d l := by
    intro h
    by_contra hno
    have hAllLeRho : ∀ l ∈ S, d l ≤ ρ := fun l hl => not_lt.1 fun h' => hno ⟨l, hl, h'⟩
    have hFilterEqS : (S.filter fun l => d l ≤ ρ) = S := Finset.filter_true_of_mem hAllLeRho
    rw [hFilterEqS] at hn
    have hk : S.card - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcard; omega
    have hk' : S.card = (S.card - 1) + 1 := by omega
    rw [← hn, hk'] at h
    have h2 := h.trans hjLe11
    nlinarith
  rcases lt_or_ge (m * n) j with hlt | hLe56
  ·
    obtain ⟨l1, hlMem7, hLiesSpec⟩ := hExistsGtRho hlt.le
    have hG : (S.filter fun l => ρ < d l).Nonempty := ⟨l1, Finset.mem_filter.2 ⟨hlMem7, hLiesSpec⟩⟩
    obtain ⟨idx36, hMassMem, hMin⟩ := Finset.exists_min_image _ d hG
    rw [Finset.mem_filter] at hMassMem
    have hDetNe51 : 0 < d idx36 := hρ.trans hMassMem.2
    have hc0 := core idx36 hMassMem.1 (fun l _ h => h.trans hMassMem.2.le)
      (fun l hl h => hMin l (Finset.mem_filter.2 ⟨hl, not_le.1 h⟩))
    have hRatioNonneg18 : 0 ≤ ρ / d idx36 := by positivity
    have hRatioLe21 : ρ / d idx36 ≤ 1 := div_le_one_of_le₀ hMassMem.2.le hDetNe51.le
    have hR := (hd idx36 hMassMem.1).2
    have hM : ρ / d idx36 ≤ min 1 (min (ρ / r) (R / ρ)) :=
      le_min hRatioLe21 (le_min (div_le_div_of_nonneg_left hρ.le hr (hd idx36 hMassMem.1).1)
        ((div_le_div_iff₀ hDetNe51 hρ).2 (by nlinarith [hMassMem.2, hR, hρ, hDetNe51])))
    calc c * ρ ^ j = c * d idx36 ^ j * (ρ / d idx36) ^ j := by rw [hsplit idx36 hDetNe51.ne', mul_assoc]
      _ ≤ c * d idx36 ^ j * ((ρ / d idx36) ^ (m * n) * (ρ / d idx36)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one hRatioNonneg18 hRatioLe21 hlt
      _ = c * d idx36 ^ j * (ρ / d idx36) ^ (m * n) * (ρ / d idx36) := by ring
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (ρ / d idx36) := mul_le_mul_of_nonneg_right hc0 hRatioNonneg18
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ /          r) (R / ρ)) :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi)
  ·
    have hFilterNonempty : (S.filter fun l => d l ≤ ρ).Nonempty := by
      rw [← Finset.card_pos, hn]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at hLe56; omega
      · exact h0
    obtain ⟨idx36, hMemFilter, hmax⟩ := Finset.exists_max_image _ d hFilterNonempty
    have hMemFilter8 := Finset.mem_filter.1 hMemFilter
    have hDetNe51 : 0 < d idx36 := hr.trans_le (hd idx36 hMemFilter8.1).1
    have hc0 := core idx36 hMemFilter8.1 (fun l hl h => hmax l (Finset.mem_filter.2 ⟨hl, h⟩))
      (fun l _ h => hMemFilter8.2.trans (le_of_not_ge h))
    have hRatioLe21 : 1 ≤ ρ / d idx36 := (one_le_div₀ hDetNe51).2 hMemFilter8.2
    have hrd := (hd idx36 hMemFilter8.1).1
    rcases eq_or_lt_of_le hLe56 with heq | hgt
    ·
      obtain ⟨l1, hlMem7, hLiesSpec⟩ := hExistsGtRho heq.ge
      have hM : min 1 (min (ρ / r) (R / ρ)) = 1 :=
        min_eq_left (le_min ((one_le_div₀ hr).2 (hrd.trans hMemFilter8.2))
          ((one_le_div₀ hρ).2 (hLiesSpec.le.trans (hd l1 hlMem7).2)))
      calc c * ρ ^ j = c * d idx36 ^ j * (ρ / d idx36) ^ (m * n) := by
            rw [hsplit idx36 hDetNe51.ne', mul_assoc, heq]
        _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
        _ = A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
            rw [hM, mul_one]
    ·
      have hM : d idx36 / ρ ≤ min 1 (min (ρ / r) (R / ρ)) :=
        le_min (div_le_one_of_le₀ hMemFilter8.2 hρ.le)
          (le_min ((div_le_div_iff₀ hρ hr).2 (by nlinarith [hMemFilter8.2, hrd, hr, hρ]))
            (div_le_div_of_nonneg_right (hd idx36 hMemFilter8.1).2 hρ.le))
      have hRatioNonneg18 : 0 < ρ / d idx36 := by positivity
      have h2 : c * ρ ^ j * (ρ / d idx36) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
        calc c * ρ ^ j * (ρ / d idx36) = c * d idx36 ^ j * (ρ / d idx36) ^ (j + 1) := by
              rw [hsplit idx36 hDetNe51.ne', pow_succ]; ring
          _ ≤ c * d idx36 ^ j * (ρ / d idx36) ^ (m * n) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRatioLe21 hgt) (by positivity)
          _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
      have h3 : c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (d idx36 / ρ) := by
        rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ hRatioNonneg18]
        exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi))

theorem complex_polynomial_pointwise_holds : NearestPointEstimate := by
  intro s m b p A r R T i hs hm hbSpec hpSpec hpi hPointBound14 hTSpec
  have hr : 0 < r := hbSpec.1
  obtain ⟨j0, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hd : ∀ l ∈ Finset.univ.erase i, r ≤ ‖b i - b l‖ ∧ ‖b i - b l‖ ≤ R :=
    fun l hl => hbSpec.2 i l (Finset.ne_of_mem_erase hl)
  have hj0MemErase : j0 ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hrR : r ≤ R := (hd j0 hj0MemErase).1.trans (hd j0 hj0MemErase).2
  have hEraseProp : ∀ idx36 ∈ Finset.univ.erase i, ∀ k : ℕ,
      ‖(taylor (b i) p).coeff k‖ * ‖b i - b idx36‖ ^ k ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖b i - b idx36‖ ‖b i - b l‖) ^ m := by
    intro idx36 hMemFilter8 k
    have h := hPointBound14 i idx36 (Finset.ne_of_mem_erase hMemFilter8)
    simp only [one_mul] at h
    exact (taylor_coeff_mul_pow_le_metric p (b i) (norm_nonneg _) k).trans h
  have hA : 0 ≤ A := by
    have h := hEraseProp j0 hj0MemErase 0
    have hP : 0 < (∏ l ∈ Finset.univ.erase i, max ‖b i - b j0‖ ‖b i - b l‖) ^ m :=
      pow_pos (Finset.prod_pos fun l _ => lt_max_of_lt_left (hr.trans_le (hd j0 hj0MemErase).1)) m
    by_contra hneg
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) hP
    have h3 : 0 ≤ ‖(taylor (b i) p).coeff 0‖ * ‖b i - b j0‖ ^ 0 := by positivity
    linarith
  have hMinNonneg : 0 ≤ min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    le_min zero_le_one (le_min (by positivity) (div_nonneg (hr.le.trans hrR) (norm_nonneg _)))
  have hProdMaxPowLe : (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m ≤
      2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
    have h1 : ∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖ ≤
        ∏ l ∈ Finset.univ.erase i, (2 * ‖T - b l‖) := by
      apply Finset.prod_le_prod₀ (fun l _ => le_max_of_le_left (norm_nonneg _))
      intro l _
      have h := hTSpec l
      have h' : ‖b i - b l‖ ≤ ‖b i - T‖ + ‖T - b l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (b i) T] at h'
      exact max_le (by linarith [norm_nonneg (T - b l)]) (by linarith)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have h2 : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ 2 ^ s := by
      apply pow_le_pow_right₀ one_le_two
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hProdNormNonneg : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖T - b l‖ :=
      Finset.prod_nonneg fun l _ => by positivity
    calc (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m
        ≤ (2 ^ s * ∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => le_max_of_le_left (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hProdNormNonneg)
      _ = 2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          rw [mul_pow, ← pow_mul]
  have hBoundFactorNonneg : 0 ≤ (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    have : 0 ≤ (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m :=
      pow_nonneg (Finset.prod_nonneg fun l _ => by positivity) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) this) hMinNonneg
  rcases eq_or_lt_of_le (norm_nonneg (T - b i)) with h0 | hρ
  · have hT : T = b i := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    have : ‖p.eval T‖ = 0 := by rw [hT, hpi, norm_zero]
    rw [this]
    exact hBoundFactorNonneg
  have hTaylorDegLe : (taylor (b i) p).natDegree ≤ (s - 2) * m := by
    rw [Polynomial.natDegree_taylor]; exact hpSpec
  have heval : p.eval T = (taylor (b i) p).eval (T - b i) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have hB : 0 ≤ A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (Finset.prod_nonneg fun l _ =>
      le_max_of_le_left (norm_nonneg _)) m)) hMinNonneg
  have hTaylorCoeffProp : ∀ k ∈ Finset.range ((taylor (b i) p).natDegree + 1),
      ‖(taylor (b i) p).coeff k * (T - b i) ^ k‖ ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    intro k hk
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos k with hkZero | hkBound5
    · rw [hkZero, Polynomial.taylor_coeff_zero, hpi, norm_zero, zero_mul]
      exact hB
    · have hkle : k ≤ ((Finset.univ.erase i).card - 1) * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.mem_range.1 hk
        have h2 : s - 1 - 1 = s - 2 := by omega
        rw [h2]
        exact (Nat.le_of_lt_succ h1).trans hTaylorDegLe
      exact pointwise_bound_from_branch_metric (Finset.univ.erase i) (fun l => ‖b i - b l‖) m k hm hr hd hρ hA
        (norm_nonneg _) hkBound5 hkle (fun idx36 hMemFilter8 => hEraseProp idx36 hMemFilter8 k)
  have hsum : ‖p.eval T‖ ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
      (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
        min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
    rw [heval, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul _ _ _ hTaylorCoeffProp
    rw [Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hTaylorDegAddOneLe : ((taylor (b i) p).natDegree + 1 : ℝ) ≤ s * m + 1 := by
    have h1 : (taylor (b i) p).natDegree ≤ s * m :=
      hTaylorDegLe.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : ((taylor (b i) p).natDegree : ℝ) ≤ s * m := by exact_mod_cast h1
    linarith
  calc ‖p.eval T‖
      ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
          (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := hsum
    _ ≤ (s * m + 1) * (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := mul_le_mul_of_nonneg_right hTaylorDegAddOneLe hB
    _ ≤ (s * m + 1) * (A * (2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m) *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdMaxPowLe hA) hMinNonneg
    _ = (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
