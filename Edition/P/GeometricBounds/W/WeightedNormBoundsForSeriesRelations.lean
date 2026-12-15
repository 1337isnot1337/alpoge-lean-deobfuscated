/- Reading edition
Develops truncated weighted norm estimates and uses distinct relation weights to extend
initial coefficient bounds for Z to every degree when v(a) ≥ 1.
-/

import Mathlib

noncomputable section

open PowerSeries Finset

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedNormEstimates

section

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {r : ℝ}

variable (v) in
private def truncatedNorm2 (r : ℝ) (W : ℕ) (q : PowerSeries E) : ℝ :=
  ∑ k ∈ range (W + 1), v (coeff k q) * r ^ k

private theorem weighted_norm_nonneg (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) : 0 ≤ truncatedNorm2 v r W q :=
  sum_nonneg fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem weighted_coeff_le_weighted_norm (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries E) :
    v (coeff k q) * r ^ k ≤ truncatedNorm2 v r W q :=
  single_le_sum (f := fun k => v (coeff k q) * r ^ k) (fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

private theorem weighted_norm_mono_cutoff (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries E) :
    truncatedNorm2 v r W q ≤ truncatedNorm2 v r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem weighted_norm_add_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncatedNorm2 v r W (p + q) ≤ truncatedNorm2 v r W p + truncatedNorm2 v r W q := by
  unfold truncatedNorm2
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (pow_nonneg hr k)

private theorem weighted_norm_neg (W : ℕ) (q : PowerSeries E) : truncatedNorm2 v r W (-q) = truncatedNorm2 v r W q := by
  unfold truncatedNorm2
  simp only [map_neg, AbsoluteValue.map_neg]

private theorem weighted_norm_sub_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncatedNorm2 v r W (p - q) ≤ truncatedNorm2 v r W p + truncatedNorm2 v r W q := by
  rw [sub_eq_add_neg, ← weighted_norm_neg (q := q)]
  exact weighted_norm_add_le hr W p (-q)

private theorem weighted_norm_C_mul (W : ℕ) (c : E) (q : PowerSeries E) :
    truncatedNorm2 v r W (C c * q) = v c * truncatedNorm2 v r W q := by
  unfold truncatedNorm2
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private theorem weighted_norm_sum_le (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries E) :
    truncatedNorm2 v r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, truncatedNorm2 v r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncatedNorm2]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (weighted_norm_add_le hr W _ _).trans (add_le_add_right ih _)

private theorem weighted_norm_one (W : ℕ) : truncatedNorm2 v r W 1 = 1 := by
  unfold truncatedNorm2
  rw [sum_range_succ']
  simp [coeff_one]

private theorem weighted_norm_succ_X_mul (W : ℕ) (q : PowerSeries E) :
    truncatedNorm2 v r (W + 1) (X * q) = r * truncatedNorm2 v r W q := by
  unfold truncatedNorm2
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem weighted_norm_zero_X_mul (q : PowerSeries E) : truncatedNorm2 v r 0 (X * q) = 0 := by
  simp [truncatedNorm2, coeff_zero_X_mul]

private theorem weighted_norm_X_mul_le (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) :
    truncatedNorm2 v r W (X * q) ≤ r * truncatedNorm2 v r W q := by
  cases W with
  | zero => rw [weighted_norm_zero_X_mul]; exact mul_nonneg hr (weighted_norm_nonneg hr _ _)
  | succ W =>
    rw [weighted_norm_succ_X_mul]
    exact mul_le_mul_of_nonneg_left (weighted_norm_mono_cutoff hr (by omega) q) hr

private theorem weighted_norm_X_pow_mul_le (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries E) :
    truncatedNorm2 v r W (X ^ j * q) ≤ r ^ j * truncatedNorm2 v r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (weighted_norm_X_mul_le hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

private theorem weighted_norm_succ_X_pow_mul_le (hr : 0 ≤ r) (W : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries E) :
    truncatedNorm2 v r (W + 1) (X ^ j * q) ≤ r ^ j * truncatedNorm2 v r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, weighted_norm_succ_X_mul, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_norm_X_pow_mul_le hr W i q) hr

private theorem weighted_norm_mul_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncatedNorm2 v r W (p * q) ≤ truncatedNorm2 v r W p * truncatedNorm2 v r W q := by
  unfold truncatedNorm2
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (v (coeff i p) * r ^ i) * (v (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (v.nonneg _) (pow_nonneg hr i)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j))
  calc ∑ k ∈ range (W + 1), v (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hr k)).trans (le_of_eq ?_)
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, map_mul, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

private theorem weighted_norm_succ_mul_le_of_zero (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : truncatedNorm2 v r (W + 1) (p * q) ≤ truncatedNorm2 v r W p * truncatedNorm2 v r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, weighted_norm_succ_X_mul]
  cases W with
  | zero => rw [weighted_norm_zero_X_mul, weighted_norm_zero_X_mul]; simp
  | succ W =>
    rw [weighted_norm_succ_X_mul, weighted_norm_succ_X_mul, weighted_norm_succ_X_mul]
    calc r * (r * truncatedNorm2 v r W (p' * q'))
        ≤ r * (r * (truncatedNorm2 v r W p' * truncatedNorm2 v r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weighted_norm_mul_le hr W p' q') hr) hr
      _ = r * truncatedNorm2 v r W p' * (r * truncatedNorm2 v r W q') := by ring

private theorem weighted_norm_pow_le (hr : 0 ≤ r) (W n : ℕ) (p : PowerSeries E) :
    truncatedNorm2 v r W (p ^ n) ≤ truncatedNorm2 v r W p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weighted_norm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weighted_norm_mul_le hr W _ _).trans
      (mul_le_mul_of_nonneg_right ih (weighted_norm_nonneg hr W p))

private theorem weighted_norm_mul_sub_one_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} {x y : ℝ}
    (hp : truncatedNorm2 v r W (p - 1) ≤ x) (hq : truncatedNorm2 v r W (q - 1) ≤ y) :
    truncatedNorm2 v r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := weighted_norm_nonneg (v := v) hr W (p - 1)
  have h0q := weighted_norm_nonneg (v := v) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc truncatedNorm2 v r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ truncatedNorm2 v r W (p - 1) * truncatedNorm2 v r W (q - 1) + truncatedNorm2 v r W (p - 1)
          + truncatedNorm2 v r W (q - 1) :=
        (weighted_norm_add_le hr W _ _).trans (add_le_add_left ((weighted_norm_add_le hr W _ _).trans
          (add_le_add_left (weighted_norm_mul_le hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

private theorem one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ x * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private theorem weighted_norm_pow_sub_one_le (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries E} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hp : truncatedNorm2 v r W (p - 1) ≤ x) (n : ℕ) : truncatedNorm2 v r W (p ^ n - 1) ≤ x * 2 ^ n := by
  have key : truncatedNorm2 v r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
    induction n with
    | zero => simp [truncatedNorm2]
    | succ n ih =>
      rw [pow_succ]
      exact (weighted_norm_mul_sub_one_le hr W ih hp).trans (le_of_eq (by ring))
  have := one_add_pow_sub_one_le hx0 hx1 n
  nlinarith

private theorem weighted_norm_sub_one_of_coeff_bound {q : PowerSeries E} (hq : constantCoeff q = 1) {B c : ℝ}
    (hB : 0 < B) (hc : 2 ≤ c) (W : ℕ) (hCoeffLe23 : ∀ k ≤ W, v (coeff k q) ≤ B ^ k) :
    truncatedNorm2 v (1 / (B * c)) W (q - 1) ≤ 2 / c := by
  have hc0 : 0 < c := by linarith
  unfold truncatedNorm2
  rw [sum_range_succ']
  have h0 : coeff 0 (q - 1) = 0 := by simp [hq]
  rw [h0, map_zero, zero_mul, add_zero]
  calc ∑ k ∈ range W, v (coeff (k + 1) (q - 1)) * (1 / (B * c)) ^ (k + 1)
      ≤ ∑ k ∈ range W, (1 / c) * (1 / 2) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ W := mem_range.mp hk
        simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        calc v (coeff (k + 1) q) * (1 / (B * c)) ^ (k + 1) ≤ B ^ (k + 1) * (1 / (B * c)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (hCoeffLe23 _ hk') (by positivity)
          _ = (1 / c) * (1 / c) ^ k := by rw [← mul_pow, ← pow_succ']; congr 1; field_simp
          _ ≤ (1 / c) * (1 / 2) ^ k := by
              gcongr
    _ = (1 / c) * ∑ k ∈ range W, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le W) (by positivity)
    _ = 2 / c := by ring

end

private theorem weighted_relation_coeff_sum_le_one {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (hYConst4 : PowerSeries.constantCoeff Y = 1) (hZConst : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (hDataZ : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k) (ha : 1 ≤ a) :
    ∑ i ∈ L, v (h i) * (1 / (B * (8 * 2 ^ a * 2 ^ b))) ^ w i ≤ 1 := by
  classical
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have hTwoLeT3 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set c0 : ℝ := 8 * t * u with hc0
  have hTwoLeC0 : 2 ≤ c0 := by nlinarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  have hRhoNonneg18 : 0 ≤ ρ := by positivity
  have hYSubOne : truncatedNorm2 v ρ (a * b) (Y - 1) ≤ 2 / c0 :=
    weighted_norm_sub_one_of_coeff_bound hYConst4 hB hTwoLeC0 (a * b) fun k _ => hY k
  have hZSubOne : truncatedNorm2 v ρ (a * b) (Z - 1) ≤ 2 / c0 :=
    weighted_norm_sub_one_of_coeff_bound hZConst hB hTwoLeC0 (a * b) hDataZ
  have hRatioNonneg17 : 0 ≤ 2 / c0 := by positivity
  have hRatioLeOne5 : 2 / c0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hTwoLeC0
  have hxu : 2 / c0 * u = 1 / (4 * t) := by rw [hc0]; field_simp; ring
  have hxt : 2 / c0 * t = 1 / (4 * u) := by rw [hc0]; field_simp; ring
  have hInvFourT : 1 / (4 * t) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hInvFourU : 1 / (4 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hPowNormLe : truncatedNorm2 v ρ (a * b) (Y ^ b - 1) ≤ 2 / c0 * u :=
    weighted_norm_pow_sub_one_le hRhoNonneg18 (a * b) hRatioNonneg17 hRatioLeOne5 hYSubOne b
  have hZPowSubOne : truncatedNorm2 v ρ (a * b) (Z ^ a - 1) ≤ 2 / c0 * t :=
    weighted_norm_pow_sub_one_le hRhoNonneg18 (a * b) hRatioNonneg17 hRatioLeOne5 hZSubOne a
  have hP : ∀ i ∈ L, truncatedNorm2 v ρ (a * b) (Y ^ e i * Z ^ f i - 1) ≤ 1 / 2 := by
    intro i hi
    have h1 := weighted_norm_pow_sub_one_le hRhoNonneg18 (a * b) hRatioNonneg17 hRatioLeOne5 hYSubOne (e i)
    have h2 := weighted_norm_pow_sub_one_le hRhoNonneg18 (a * b) hRatioNonneg17 hRatioLeOne5 hZSubOne (f i)
    have hTwoPowLeU : (2 : ℝ) ^ e i ≤ u := pow_le_pow_right₀ (by norm_num) (he i hi)
    have hf' : (2 : ℝ) ^ f i ≤ t := pow_le_pow_right₀ (by norm_num) (hf i hi)
    have hx1 : 2 / c0 * 2 ^ e i ≤ 1 / 8 := by
      calc 2 / c0 * 2 ^ e i ≤ 2 / c0 * u := mul_le_mul_of_nonneg_left hTwoPowLeU hRatioNonneg17
        _ ≤ 1 / 8 := by rw [hxu]; exact hInvFourT
    have hx2 : 2 / c0 * 2 ^ f i ≤ 1 / 4 := by
      calc 2 / c0 * 2 ^ f i ≤ 2 / c0 * t := mul_le_mul_of_nonneg_left hf' hRatioNonneg17
        _ ≤ 1 / 4 := by rw [hxt]; exact hInvFourU
    have hCoefENonneg : 0 ≤ 2 / c0 * 2 ^ e i := by positivity
    have hCoefFNonneg : 0 ≤ 2 / c0 * 2 ^ f i := by positivity
    refine (weighted_norm_mul_sub_one_le hRhoNonneg18 (a * b) h1 h2).trans ?_
    nlinarith
  set S := ∑ i ∈ L, v (h i) * ρ ^ w i with hS
  set Φ : PowerSeries E := ∑ i ∈ L, C (h i) * X ^ w i with hΦ
  set D : PowerSeries E := ∑ i ∈ L, C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1)) with hD
  have hPhiDecomp : Φ = (Y ^ b - 1) - (Z ^ a - 1) - D := by
    have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i = Φ + D := by
      rw [hΦ, hD, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linear_combination hrel - hsplit
  have hcoeff : ∀ i ∈ L, coeff (w i) Φ = h i := by
    intro i hi
    rw [hΦ, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hinj hj hi heq.symm) hji
    · intro hi'
      exact absurd hi hi'
  have hSLeNorm : S ≤ truncatedNorm2 v ρ (a * b) Φ := by
    calc S = ∑ i ∈ L, v (coeff (w i) Φ) * ρ ^ w i := sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = ∑ k ∈ L.image w, v (coeff k Φ) * ρ ^ k := (sum_image (f := fun k => v (coeff k Φ) * ρ ^ k) fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ truncatedNorm2 v ρ (a * b) Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hRhoNonneg18 k)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have := (hw i hi).2; omega)
  have hDLeHalf : truncatedNorm2 v ρ (a * b) D ≤ S / 2 := by
    calc truncatedNorm2 v ρ (a * b) D
        ≤ ∑ i ∈ L, truncatedNorm2 v ρ (a * b) (C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1))) :=
          weighted_norm_sum_le hRhoNonneg18 _ _ _
      _ ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (1 / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [weighted_norm_C_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact (weighted_norm_X_pow_mul_le hRhoNonneg18 _ _ _).trans
            (mul_le_mul_of_nonneg_left (hP i hi) (pow_nonneg hRhoNonneg18 _))
      _ = S / 2 := by rw [hS, ← sum_mul]; ring
  have hPhiNormBound : truncatedNorm2 v ρ (a * b) Φ ≤ 2 / c0 * u + 2 / c0 * t + S / 2 := by
    rw [hPhiDecomp]
    refine (weighted_norm_sub_le hRhoNonneg18 _ _ _).trans ?_
    have := weighted_norm_sub_le (v := v) hRhoNonneg18 (a * b) (Y ^ b - 1) (Z ^ a - 1)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg hRhoNonneg18 _)
  linarith

theorem series_coeff_bound_of_abs_exp_ge_one {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (hYConst4 : PowerSeries.constantCoeff Y = 1) (hZConst : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (hDataZ : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (hva : 1 ≤ v a) (k : ℕ) : v (PowerSeries.coeff k Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ k := by
  classical
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      norm_num at hva
    · exact h0
  have hS := weighted_relation_coeff_sum_le_one v L h w e f a b Y Z B hYConst4 hZConst hrel hw hinj he hf hB hY hDataZ ha
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have hTwoLeT3 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hat : (a : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set c0 : ℝ := 8 * t * u with hc0
  set c1 : ℝ := 64 * t ^ 4 * u ^ 2 with hc1
  have hTwoPowEqC1 : (2 : ℝ) ^ (4 * a + 2 * b + 6) = c1 := by
    rw [hc1, ht, hu, pow_add, pow_add, pow_mul', pow_mul']
    norm_num
    ring
  have hTwoLeC2 : 2 ≤ c1 := by
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h3 : 1 ≤ t ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc1]
    linarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  set r : ℝ := 1 / (B * c1) with hr
  have hRhoNonneg18 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hc0Ne : c0 ≠ 0 := by positivity
  have hc1Ne : c1 ≠ 0 := by positivity
  have hBNe : B ≠ 0 := hB.ne'
  have hrEq : r = ρ * (c0 / c1) := by
    rw [hr, hρ]
    field_simp
  have hRatioNonneg : 0 ≤ c0 / c1 := by positivity
  have hRatioLeOne : c0 / c1 ≤ 1 := by
    rw [div_le_one (by positivity), hc0, hc1]
    have h1 : 1 ≤ t ^ 3 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hu1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * t * u)
    nlinarith
  have hH : ∑ i ∈ L, v (h i) * r ^ w i ≤ c0 / c1 := by
    calc ∑ i ∈ L, v (h i) * r ^ w i ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (c0 / c1) := by
          refine sum_le_sum fun i hi => ?_
          rw [hrEq, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hRatioNonneg hRatioLeOne (by have := (hw i hi).1; omega))
            (pow_nonneg hRhoNonneg18 _)
      _ = (∑ i ∈ L, v (h i) * ρ ^ w i) * (c0 / c1) := by rw [sum_mul]
      _ ≤ 1 * (c0 / c1) := mul_le_mul_of_nonneg_right hS hRatioNonneg
      _ = c0 / c1 := one_mul _
  have hRatioNonneg17 : 0 ≤ 2 / c1 := by positivity
  have hRatioLeOne5 : 2 / c1 ≤ 1 := by rw [div_le_one (by linarith)]; exact hTwoLeC2
  have hYBoundW : ∀ W, truncatedNorm2 v r W (Y - 1) ≤ 2 / c1 := fun W =>
    weighted_norm_sub_one_of_coeff_bound hYConst4 hB hTwoLeC2 W fun k _ => hY k
  set δ : PowerSeries E := Z - 1 with hδ
  set T : PowerSeries E := ∑ j ∈ range a, (Z ^ j - 1) with hT
  have hDeltaConst : constantCoeff δ = 0 := by rw [hδ, map_sub, hZConst, map_one, sub_self]
  have hTConst : constantCoeff T = 0 := by
    rw [hT, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_sub, map_pow, hZConst, one_pow, map_one, sub_self]
  have hCDelta : C (a : E) * δ = (Y ^ b - 1) - δ * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg : (∑ j ∈ range a, Z ^ j) * (Z - 1) = Z ^ a - 1 := geom_sum_mul Z a
    have hGeomSum : ∑ j ∈ range a, Z ^ j = T + C (a : E) := by
      rw [hT, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      ring
    rw [hGeomSum] at hg
    linear_combination hg + hrel
  set η : ℝ := 1 / (2 * t ^ 2) with hη
  have hEtaNonneg : 0 ≤ η := by positivity
  have hEtaT : η * t ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have hEtaLeOne : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hind : ∀ W, truncatedNorm2 v r W δ ≤ η := by
    intro W
    induction W with
    | zero =>
      have : truncatedNorm2 v r 0 δ = 0 := by simp [truncatedNorm2, hDeltaConst]
      rw [this]
      exact hEtaNonneg
    | succ W ih =>
      have hTBound : truncatedNorm2 v r W T ≤ a * (η * t) := by
        refine (weighted_norm_sum_le hr0 W _ _).trans ?_
        calc ∑ j ∈ range a, truncatedNorm2 v r W (Z ^ j - 1) ≤ ∑ j ∈ range a, η * t := by
              refine sum_le_sum fun j hj => ?_
              refine (weighted_norm_pow_sub_one_le hr0 W hEtaNonneg hEtaLeOne ih j).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ hEtaNonneg
              exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le
          _ = a * (η * t) := by rw [sum_const, card_range, nsmul_eq_mul]
      have hDeltaTBound : truncatedNorm2 v r (W + 1) (δ * T) ≤ η * (a * (η * t)) :=
        (weighted_norm_succ_mul_le_of_zero hr0 W hDeltaConst hTConst).trans
          (mul_le_mul ih hTBound (weighted_norm_nonneg hr0 W T) hEtaNonneg)
      have hPowNormLe : truncatedNorm2 v r (W + 1) (Y ^ b - 1) ≤ 2 / c1 * u :=
        weighted_norm_pow_sub_one_le hr0 (W + 1) hRatioNonneg17 hRatioLeOne5 (hYBoundW (W + 1)) b
      have hYW : truncatedNorm2 v r W Y ≤ 2 := by
        have := weighted_norm_add_le (v := v) hr0 W (Y - 1) 1
        rw [sub_add_cancel, weighted_norm_one] at this
        linarith [hYBoundW W]
      have hZW : truncatedNorm2 v r W Z ≤ 2 := by
        have := weighted_norm_add_le (v := v) hr0 W δ 1
        rw [hδ, sub_add_cancel, weighted_norm_one] at this
        linarith
      have hsum : truncatedNorm2 v r (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
          ≤ c0 / c1 * (u * t) := by
        refine (weighted_norm_sum_le hr0 _ _ _).trans ?_
        calc ∑ i ∈ L, truncatedNorm2 v r (W + 1) (C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
            ≤ ∑ i ∈ L, v (h i) * r ^ w i * (u * t) := by
              refine sum_le_sum fun i hi => ?_
              rw [show C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) by ring,
                weighted_norm_C_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
              refine (weighted_norm_succ_X_pow_mul_le hr0 W (hw i hi).1 _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
              have hYPowBound : truncatedNorm2 v r W (Y ^ e i) ≤ u :=
                (weighted_norm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (weighted_norm_nonneg hr0 W Y) hYW _).trans
                  (pow_le_pow_right₀ (by norm_num) (he i hi)))
              have hZPowBound : truncatedNorm2 v r W (Z ^ f i) ≤ t :=
                (weighted_norm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (weighted_norm_nonneg hr0 W Z) hZW _).trans
                  (pow_le_pow_right₀ (by norm_num) (hf i hi)))
              exact (weighted_norm_mul_le hr0 W _ _).trans
                (mul_le_mul hYPowBound hZPowBound (weighted_norm_nonneg hr0 W _) (by linarith))
          _ = (∑ i ∈ L, v (h i) * r ^ w i) * (u * t) := by rw [sum_mul]
          _ ≤ c0 / c1 * (u * t) := mul_le_mul_of_nonneg_right hH (by positivity)
      have hDeltaBound : v (a : E) * truncatedNorm2 v r (W + 1) δ ≤ 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) := by
        rw [← weighted_norm_C_mul, hCDelta]
        have h1 := weighted_norm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1 - δ * T)
          (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
        have h2 := weighted_norm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1) (δ * T)
        linarith
      have e1 : 2 / c1 * u = η * (1 / (16 * t ^ 2 * u)) := by rw [hη, hc1]; field_simp; ring
      have e2 : c0 / c1 * (u * t) = η / 4 := by rw [hη, hc0, hc1]; field_simp; ring
      have hEtaHalf : η * (a * (η * t)) ≤ η / 2 := by
        have h1 : η * (a * (η * t)) ≤ η * (t * (η * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat (by positivity)) hEtaNonneg
        have h2 : η * (t * (η * t)) = η * (η * t ^ 2) := by ring
        rw [h2, hEtaT] at h1
        linarith
      have hInvBound : 1 / (16 * t ^ 2 * u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hnum : 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) ≤ η := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left hInvBound hEtaNonneg
        linarith
      have hNormNonneg4 := weighted_norm_nonneg (v := v) hr0 (W + 1) δ
      have hle := le_mul_of_one_le_left hNormNonneg4 hva
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_eq_constantCoeff_apply, hZConst]
  · have hCoeffZ : coeff k Z = coeff k δ := by
      rw [hδ, map_sub, coeff_one]
      simp [hk.ne']
    have h1 : v (coeff k Z) * r ^ k ≤ 1 := by
      rw [hCoeffZ]
      exact ((weighted_coeff_le_weighted_norm hr0 le_rfl δ).trans (hind k)).trans hEtaLeOne
    rw [hTwoPowEqC1]
    rw [hr, one_div_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedNormEstimates
