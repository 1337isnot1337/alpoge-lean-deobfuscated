/- Reading edition
Proves that integers coprime to q are units at q-adic places, and that roots of
polynomials whose coefficient sizes have q-integral exponents also have q-integral
exponents, with a tangent congruence.
-/

import P.Arithmetic.N.NonarchimedeanRootExponentInduction

section

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm

theorem natCast_eq_one_of_coprime : coprimeNatAbsValueOne := by
  intro L _ w q m hq hw hwq hm
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : w (q : L) * w (m.gcdB q : L) < 1 :=
    calc _ ≤ w (q : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hwq
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

end ArithmeticCore.UniformExplicitBoundsForm

end

end

section

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm

open Finset

private theorem nonarch_abs_sum_lt_of_pos {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem exists_pair_abs_eq_of_sum_eq_zero {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (n : ℕ)
    (t : ℕ → L) (hn : t n ≠ 0) (hsum : ∑ k ∈ range (n + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (n + 1)).exists_max_image (fun k => w (t k)) ⟨n, by simp⟩
  have hnm : w (t n) ≤ w (t m) := hmax n (by simp)
  have hWPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hn) hnm
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hWPos
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (n + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (n + 1)).erase m, t k) < w (t m) :=
      nonarch_abs_sum_lt_of_pos hna _ t hWPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hSumErase : ∑ k ∈ (range (n + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hSumErase, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, hkWeight⟩ := key
  have hKNeM : k ≠ m := ne_of_mem_erase hk
  have hKLeN : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have htkNeZero : t k ≠ 0 := fun h => by simp [h] at hkWeight; linarith
  rcases lt_or_gt_of_ne hKNeM with h | h
  · exact ⟨k, m, h, hmn, htkNeZero, hm0, hkWeight⟩
  · exact ⟨m, k, h, hKLeN, hm0, htkNeZero, hkWeight.symm⟩

private theorem not_dvd_den_sub_div_nat_succ {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (hWitness : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hWitness h
  · exact hn h

theorem root_exponent_q_integral : rootNormRationalExponent := by
  intro L _ w q m N c e y hq hMPos2 hna hN hy hLeadNe hsum hBound
  have hNPos : (0 : ℝ) < N := lt_trans one_pos hN
  obtain ⟨a, b, hab, hARange, ha0, hBRange, heq⟩ :=
    exists_pair_abs_eq_of_sum_eq_zero hna m (fun k => c k * y ^ k) (mul_ne_zero hLeadNe (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hBRange
  obtain ⟨hda, hwa⟩ := hBound a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hBound (a + n + 1) hARange hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), not_dvd_den_sub_div_nat_succ hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hWPow : w y ^ (n + 1) = N ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : N ^ (-(e a : ℝ)) = N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : N ^ (-(e a : ℝ)) * w y ^ a =
          (N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : N ^ ((e (a + n + 1) : ℝ) - e a) = N ^ (-(e a : ℝ)) / N ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hNPos]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hNPos _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hNPos _).le (Nat.succ_ne_zero n), hWPow,
    ← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]
  congr 1
  push_cast
  field_simp
  ring

end ArithmeticCore.UniformExplicitBoundsForm

end

end

section

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm

private lemma nonarch_abs_int_cast_le_one3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma one_le_abs_nat_cast_of_not_dvd2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hBezout := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hBezout
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hBezout
    push_cast at h
    exact h
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (nonarch_abs_int_cast_le_one3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (nonarch_abs_int_cast_le_one3 hw _)) hwq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma abs_rat_cast_le_one_of_not_dvd_den2 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := one_le_abs_nat_cast_of_not_dvd2 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (nonarch_abs_int_cast_le_one3 hw r.num).trans hden

private lemma not_dvd_den_add {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma not_dvd_den_mul {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma not_dvd_den_add_nat_mul {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine not_dvd_den_add hq he (not_dvd_den_mul hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma nonarch_abs_sum_lt_of_nonempty {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem tangent_ratio_congruence : weightedLogDerivCongruence := by
  intro L _ _ w q m N ρ j z hNormTwoSided e f hq hw hwq hN hρ hf hZero hG hValLeOne hSizeBound heq
  set G := ∑ i ∈ Finset.range (m + 1), (i : L) * z i with hGEq2
  have hRangeNonempty : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => w (z k)) hRangeNonempty
  have hzNe : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hk0LeM : k₀ ≤ m := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hSizeBound k₀ hk0LeM hzNe
  have hGPos : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (hNormTwoSided i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (m + 1), t i
      = ∑ i ∈ Finset.range (m + 1), z i * hNormTwoSided i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (m + 1),
          z i := by
    rw [hGEq2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hZero, mul_zero, sub_zero] at hsum
  have hGSum : G * (j - ρ * f) = -∑ i ∈ Finset.range (m + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hGSum, w.map_neg]
    refine nonarch_abs_sum_lt_of_nonempty hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiLeM : i ≤ m := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hGPos
    obtain ⟨hExpLe, hNormLe, hDetInv⟩ := hSizeBound i hiLeM hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (hNormTwoSided i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hDetInv) (hValLeOne i hiLeM)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hWitness : e i + i * f = μ
      · simpa [hWitness] using hGPos
      have hValLt : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hValEq => hWitness ?_
        rw [hNormLe, hv₀] at hValEq
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hN).mp hValEq.le)
          ((Real.rpow_le_rpow_left_iff hN).mp hValEq.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine abs_rat_cast_le_one_of_not_dvd_den2 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine not_dvd_den_add hq (not_dvd_den_add_nat_mul hq i hExpLe hf) ?_
        rw [Rat.neg_den]
        exact not_dvd_den_add_nat_mul hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hValLt
        _ ≤ w G := hValLeOne k₀ hk0LeM
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hGPos).mp hlt

end ArithmeticCore.UniformExplicitBoundsForm

end

end
