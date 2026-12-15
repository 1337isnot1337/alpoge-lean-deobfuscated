/- Reading edition
Combines a derivative Bézout identity and auxiliary estimates to reduce the large prime
square tail bound, controlling shifted roots and prime power exponents.
-/

module

public import P.Consequences.P.PowerFreeValueDensityReductions

public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset Real Filter Topology

private theorem card_shifted_roots_le_nat_degree_mul (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem exponent_le_of_power_size_bounds {C P X η t : ℝ} {k j : ℕ} (hP : X ^ (η / 2) ≤ P)
    (hX : 1 ≤ X) (hη : 0 ≤ η) (hj : 3 ≤ η / 2 * j) (hXC : 4 * |C| < X) (hPos12 : 0 ≤ t)
    (ht : t ≤ 2 * X) (hk : P ^ k ≤ C * t ^ 2) : k ≤ j := by
  by_contra h
  push Not at h
  have hP1 : 1 ≤ P := (Real.one_le_rpow hX (by positivity)).trans hP
  have h1 : X ^ 3 ≤ P ^ j := by
    calc X ^ 3 = X ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast X 3).symm
      _ ≤ X ^ (η / 2 * j) := Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast hj)
      _ = (X ^ (η / 2)) ^ j := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ P ^ j := pow_le_pow_left₀ (by positivity) hP j
  have h2 : P ^ j ≤ P ^ k := pow_le_pow_right₀ hP1 h.le
  have h3 : C * t ^ 2 ≤ |C| * (2 * X) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPos12 ht 2) (abs_nonneg C))
  have hX2 : 0 < X ^ 2 := by positivity
  have h4 : |C| * (2 * X) ^ 2 < X ^ 3 := by nlinarith
  linarith

open scoped Classical in
theorem large_prime_square_tail_reduction : LargePrimeSquareTailReduction := by
  intro hBezoutAux hMid hConjEq hPrimeBound8 f hf η hη δ hδ
  have hf' : (f.map (algebraMap ℤ ℚ)).Separable := by
    have : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
    rwa [this]
  obtain ⟨u, v, D, hD, huv⟩ := hBezoutAux ℤ ℚ f hf'
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  obtain ⟨l, hl, hIndexJ⟩ := hPrimeBound8 f hf
  set r := f.natDegree with hr
  set hInvJNonneg : ℕ := ⌈6 / η⌉₊ with hj0
  set J : ℕ := ⌈4 * hInvJNonneg / δ⌉₊ + 1 with hJDef2
  obtain ⟨C, hC⟩ := hIndexJ J
  set z : ℕ := D.natAbs + ⌈12 * r / δ⌉₊ + 1 with hzDef
  have hTripleBound3 : 3 ≤ η / 2 * hInvJNonneg := by
    have h := Nat.le_ceil (6 / η)
    rw [div_le_iff₀ hη] at h
    linarith
  have hJPos : (0 : ℝ) < J := by positivity
  have hFourMulLeDeltaJ : 4 * (hInvJNonneg : ℝ) ≤ δ * J := by
    have h := Nat.le_ceil (4 * (hInvJNonneg : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈4 * (hInvJNonneg : ℝ) / δ⌉₊ : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈4 * (hInvJNonneg : ℝ) / δ⌉₊ ≤ J)
    nlinarith
  have hLt : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hLt
  have hzr : 12 * (r : ℝ) ≤ δ * z := by
    have h := Nat.le_ceil (12 * (r : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈12 * (r : ℝ) / δ⌉₊ : ℝ) ≤ z := by
      exact_mod_cast (by omega : ⌈12 * (r : ℝ) / δ⌉₊ ≤ z)
    nlinarith
  have ev : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (J * l : ℝ) + 1 ≤ X ∧ 4 * |C| < X ∧
      (z : ℝ) ≤ X ^ (η / 2) ∧ 4 * (hInvJNonneg * l + r * J) / δ ≤ X ^ η :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop hη).eventually_ge_atTop _))))
  obtain ⟨X₀, hXZero2⟩ := eventually_atTop.mp ev
  refine ⟨z, X₀, fun X hX a H ha hHomogeneous3 hH => ?_⟩
  obtain ⟨hX1, hJAux4, hXC, hXNe, hHAux8⟩ := hXZero2 X hX
  set P : ℝ := H / z with hPEq
  have hXPowNonneg6 : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have hRestriction2 : X ^ (η / 2) ≤ P := by
    rw [hPEq, le_div_iff₀ hzpos]
    have h0 : 0 ≤ X ^ (η / 2) := by positivity
    nlinarith
  set hBOne := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS
  have hsplit : #{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} ≤
      #hBOne + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, hFAux6, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      refine mem_filter.mpr ⟨hm, p, hp, hFAux6, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hPEq, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have hMinorsCard : (#hBOne : ℝ) ≤ δ * H / 4 := by
    refine (hMid f u v D huv a H z hLt).trans ?_
    rw [div_le_iff₀ hzpos]
    have hHNonneg : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hE := hConjEq S a H l J hInvJNonneg hl (filter_subset _ _)
  have hELe : #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
      hInvJNonneg < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    refine le_trans (card_le_card fun m hm => ?_) (card_shifted_roots_le_nat_degree_mul f hfNe
      (Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ))) l J)
    obtain ⟨hIntegralAux, hMJ⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hIntegralAux, ?_⟩
    by_contra hZeroTerm
    push Not at hZeroTerm
    obtain ⟨hm1, hHalfBound⟩ := mem_Ioc.mp hIntegralAux
    have hOneLeM : (a : ℝ) - J * l < m := by exact_mod_cast hm1
    have hSumBound31 : (m : ℝ) ≤ a + H := by exact_mod_cast hHalfBound
    have hIff : |(m : ℝ)| + 1 ≤ 2 * X := by
      have hJLog : (0 : ℝ) ≤ J * l := by positivity
      have : |(m : ℝ)| ≤ X + J * l := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hP1 : 1 ≤ P := (Real.one_le_rpow hX1 (by positivity)).trans hRestriction2
    have hk := hC m P hP1 hZeroTerm
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have := exponent_le_of_power_size_bounds hRestriction2 hX1 hη.le hTripleBound3 hXC (by positivity) hIff hk
    omega
  have hSumBound2 : (#S : ℝ) ≤ δ * H / 2 := by
    have h : (J : ℝ) * #S ≤ hInvJNonneg * (H + J * l) + J * (r * J) := by
      have h' : J * #S ≤ hInvJNonneg * (H + J * l) + J * (r * J) :=
        hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hELe) _)
      exact_mod_cast h'
    have hHX : 4 * (hInvJNonneg * l + r * J) / δ ≤ H := hHAux8.trans hH
    rw [div_le_iff₀ hδ] at hHX
    have hHNonneg : (0 : ℝ) ≤ H := by positivity
    have hAux : (J : ℝ) * #S ≤ J * (δ * H / 2) := by nlinarith
    exact le_of_mul_le_mul_left hAux hJPos
  calc (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #hBOne + #S := by exact_mod_cast hsplit
    _ ≤ δ * H / 4 + δ * H / 2 := add_le_add hMinorsCard hSumBound2
    _ ≤ δ * H := by nlinarith [show (0 : ℝ) ≤ H by positivity]

end ArithmeticResults
