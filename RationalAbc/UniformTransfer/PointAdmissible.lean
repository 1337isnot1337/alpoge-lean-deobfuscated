import RationalAbc.UniformTransfer.Pointwise

/-!
# Admissible exponents at the extended point

Fix k ≥ 1 and an integer 1 < q ≤ 2 (4kJ)^10 with J ≥ (10⁴ k⁸ (Q + 1))². Then
log q ≤ J / (40 k⁶), Q log q ≤ J and Q k² ≤ J (`auxiliary_prime_bounds`).
The common exponent I = ⌈J / (4 (n + 1) k² log q)⌉ satisfies
J / (4 (n + 1) k²) ≤ I log q ≤ J / (4 (n + 1) k²) + log q when
log q > 0 and J ≥ 0 (`exponentScale_bounds`). The rounded weight
⌈4 (n + 1) k² τ_l⌉₊ rounds τ_l up to a multiple of 1 / (4 (n + 1) k²),
and I turns that step into a power of q. Under the hypotheses of
`ExtendedPointAdmissible`, `extended_point_admissible` checks each
extended coordinate separately: the old coordinates, the homogenizing
coordinate, and the value, power of q, remainder and quotient attached to
every factor.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- Project 11 · P.M65297 · lines 9–305
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma heightScale_pos (hk : 1 ≤ k) : (0 : ℝ) < heightScale k := by
  unfold heightScale; exact_mod_cast (show 0 < 4 * k by omega)

private lemma weightDenominator_pos (hk : 1 ≤ k) : (0 : ℝ) < weightDenominator n k := by
  unfold weightDenominator; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma auxiliary_prime_bounds {Q q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hJ : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (hqJ : (q : ℝ) ≤ 2 * (heightScale k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ weightSlack k * J ∧ Q * Real.log q ≤ J ∧
      (Q : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at hJ; linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hK
  have hK68 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
  have hK28 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
  have hQnonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hmQ1 : 10 ^ 4 * ((Q : ℝ) + 1) ≤ m := by nlinarith
  have hmQk : (Q : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hK28 hQnonneg]
  have hm1 : 1 ≤ m := by nlinarith
  have hmJ : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have hSqrt : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have hScale : (heightScale k : ℝ) = 4 * k := by unfold heightScale; push_cast; ring
  have hScaleJ : 0 < (heightScale k : ℝ) * J := mul_pos (heightScale_pos hk) (by linarith)
  have hW : (heightScale k : ℝ) * J ≤ J * J := by
    rw [hScale]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hq0 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((heightScale k : ℝ) * J) ^ 10) := Real.log_le_log hq0 hqJ
      _ = Real.log 2 + 10 * Real.log ((heightScale k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hScaleJ.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_two_sqrt (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have hBound : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * hSqrt
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [weightSlack, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q : ℝ) ≤ m by linarith) hL.le]

private lemma exponentScale_bounds {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < weightDenominator n k) :
    J / weightDenominator n k ≤ exponentScale n k q J * Real.log q ∧
      (exponentScale n k q J : ℝ) * Real.log q ≤ J / weightDenominator n k + Real.log q := by
  have h0 : 0 ≤ J / ((weightDenominator n k : ℝ) * Real.log q) := by positivity
  have he : J / ((weightDenominator n k : ℝ) * Real.log q) * Real.log q = J / weightDenominator n k := by
    field_simp
  unfold exponentScale
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((weightDenominator n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / weightDenominator n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma abs_le_exp_height (x : ℤ) : |(x : ℝ)| ≤ Real.exp (integerLogHeight x) := by
  rw [integerLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma integerLogHeight_of_pos {U : ℤ} (h : 0 < U) : integerLogHeight U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [integerLogHeight, abs_of_pos (by linarith), max_eq_right h1]

private lemma mul_log_le_height {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ integerLogHeight U := by
  rw [integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma height_le_mul_log {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    integerLogHeight y ≤ i * Real.log q := by
  rw [integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma pow_log_bracket {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma support_card_le (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma abs_eval_le (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {Q₀ : ℕ} {J : ℝ} (hQ₀pos : 0 < Q₀)
    (hc : ∀ a, (Q₀ : ℝ) * integerLogHeight (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / Q₀) * B ^ maxWeight w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : integerLogHeight (U.coeff d) ≤ J / Q₀ := by
    rw [le_div_iff₀ (by exact_mod_cast hQ₀pos)]; linarith [hc d]
  refine mul_le_mul ((abs_le_exp_height _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ maxWeight w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma height_le_scaled_weight {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < weightDenominator n k) {x : ℤ} {t : ℝ} (h : integerLogHeight x ≤ t * J) :
    integerLogHeight x ≤ ((exponentScale n k q J * ⌈(weightDenominator n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (exponentScale_bounds (n := n) (k := k) (q := q) hL hJ hr).1
  calc integerLogHeight x ≤ t * J := h
    _ = ((weightDenominator n k : ℝ) * t) * (J / weightDenominator n k) := by field_simp
    _ ≤ (⌈(weightDenominator n k : ℝ) * t⌉₊ : ℝ) * (exponentScale n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma heightScale_cancel (hk : 1 ≤ k) (x J : ℝ) :
    x / heightScale k * (heightScale k * J) = x * J ∧
      1 / (4 * (heightScale k : ℝ)) * (heightScale k * J) = J / 4 := by
  have := heightScale_pos hk
  constructor <;> field_simp

private lemma le_heightScale_mul (hk : 1 ≤ k) {J : ℝ} (hJ : 0 ≤ J) : J ≤ heightScale k * J :=
  le_mul_of_one_le_left hJ (by unfold heightScale; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma gap_le_of_le {Q : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hJ : 0 ≤ J)
    (h : a ≤ b) : (Q : ℝ) * (a - b) ≤ heightScale k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (hJ.trans (le_heightScale_mul hk hJ))

private lemma cast_mul_le {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma exponentScale_le_unitWeight {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (hJ : 0 ≤ J) (hr : (0 : ℝ) < weightDenominator n k) (hη : Real.log q ≤ weightSlack k * J) :
    (exponentScale n k q J : ℝ) * Real.log q ≤ unitWeight n k * (heightScale k * J) := by
  have h := (exponentScale_bounds (n := n) (k := k) (q := q) hL hJ hr).2
  rw [unitWeight, (heightScale_cancel hk _ _).1]
  linarith [show (1 / (weightDenominator n k : ℝ) + weightSlack k) * J =
    J / weightDenominator n k + weightSlack k * J by ring]

private lemma value_coordinate_bounds {Q q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hHeight : integerLogHeight U ≤ J / 4) (hQLog : Q * Real.log q ≤ J) (hJ : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (heightScale k : ℝ)) * (heightScale k * J) ∧
      (Q : ℝ) * (integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ heightScale k * J := by
  obtain ⟨h1, h2⟩ := pow_log_bracket hq hU
  have a1 := mul_log_le_height (by omega) h1
  have a2 := height_le_mul_log (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(heightScale_cancel hk 0 J).2]; linarith, ?_⟩
  calc (Q : ℝ) * (integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hQLog
    _ ≤ heightScale k * J := le_heightScale_mul hk hJ

private lemma remainder_coordinate_bounds {Q q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hHeight : integerLogHeight U ≤ J / 4) (hη : Real.log q ≤ weightSlack k * J) (hJ : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + weightSlack k) / heightScale k * (heightScale k * J) ∧
      (Q : ℝ) * (integerLogHeight (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ heightScale k * J := by
  obtain ⟨h1, h2⟩ := pow_log_bracket hq hU
  have a1 := mul_log_le_height (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, gap_le_of_le hk hJ
    (height_le_mul_log (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(heightScale_cancel hk _ _).1]
  push_cast
  linarith [show (1 / 4 + weightSlack k) * J = J / 4 + weightSlack k * J by ring]

private lemma abs_quotient_le {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma quotient_coordinate_bounds {Q q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hJ : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < weightDenominator n k)
    (hη : Real.log q ≤ weightSlack k * J) :
    ((exponentScale n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (weightDenominator n k : ℝ) + 2 * weightSlack k) / heightScale k * (heightScale k * J) ∧
      (Q : ℝ) * (integerLogHeight (((q : ℤ) ^ exponentScale n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ exponentScale n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((exponentScale n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ heightScale k * J := by
  obtain ⟨h1, -⟩ := pow_log_bracket hq hU
  have h2 := (exponentScale_bounds (n := n) (k := k) (q := q) hL hJ hr).2
  refine ⟨?_, gap_le_of_le hk hJ
    (height_le_mul_log (by omega) (abs_quotient_le hU _ _ h1))⟩
  rw [(heightScale_cancel hk _ _).1]
  push_cast
  linarith [show (1 / (weightDenominator n k : ℝ) + 2 * weightSlack k) * J =
    J / weightDenominator n k + 2 * (weightSlack k * J) by ring]

private lemma power_coordinate_bounds {Q Q₀ q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < weightDenominator n k)
    (hI : (exponentScale n k q J : ℝ) * Real.log q ≤ unitWeight n k * (heightScale k * J))
    (hQk : (Q : ℝ) * k ^ 2 ≤ J) (hQ : Q + 1 ≤ Q₀) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, integerLogHeight (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (hUBound : PolynomialBound k Q₀ J U)
    (hU : 0 < eval z U) :
    ((exponentScale n k q J * maxWeight (roundedWeight n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (maxWeight (roundedWeight n k τ) U : ℝ) * unitWeight n k * (heightScale k * J) ∧
      (Q : ℝ) * (integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((exponentScale n k q J * maxWeight (roundedWeight n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        heightScale k * J := by
  refine ⟨cast_mul_le hI, ?_⟩
  set I := exponentScale n k q J
  set E := maxWeight (roundedWeight n k τ) U
  have hq0 : 0 < q := by omega
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq0
  have hQ₀pos : 0 < Q₀ := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have hzBound : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ roundedWeight n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos hqReal _), Real.log_pow]
    exact (abs_le_exp_height _).trans (Real.exp_le_exp.2 (height_le_scaled_weight hL hJ hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (support_card_le U hUBound.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have hEval : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / Q₀) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q₀) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((abs_eval_le U z _ hB hzBound hQ₀pos hUBound.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / Q₀ + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / Q₀) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log hEval h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := mul_log_le_height hq0 (pow_log_bracket hq hU).1
  rw [integerLogHeight_of_pos hU] at h5
  have hBound : integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    height_le_mul_log hq0 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have hQJ : (Q : ℝ) * (J / Q₀) ≤ J := by
    have hQ₀real : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀pos
    calc (Q : ℝ) * (J / Q₀) ≤ Q₀ * (J / Q₀) := by gcongr; exact_mod_cast (by omega : Q ≤ Q₀)
      _ = J := by field_simp
  have hGap : integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / Q₀ := by
    rw [sq]; linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q : ℝ) * (k ^ 2 + J / Q₀) := mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add hQk hQJ
    _ ≤ heightScale k * J := by unfold heightScale; push_cast; nlinarith

-- Project 11 · P.M65297 · lines 307–333
theorem extended_point_admissible : ExtendedPointAdmissible := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs Q₀ Q J z ρ u g τ γ q hJ hQ hC hq hqJ l
  have hk : 1 ≤ k := by omega
  have hq1 := hq.one_lt
  obtain ⟨hL, hη, hQLog, hQk, hJpos⟩ := auxiliary_prime_bounds hk hJ hq1 hqJ
  have hr : (0 : ℝ) < weightDenominator n k := weightDenominator_pos hk
  have hI := exponentScale_le_unitWeight (n := n) hk hL hJpos.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨cast_mul_le hI,
      gap_le_of_le hk hJpos.le (height_le_scaled_weight hL hJpos.le hr (hz l).1)⟩
  · refine ⟨hI, gap_le_of_le hk hJpos.le ?_⟩
    simp only [extendedPoint, integerLogHeight, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨hUBound, -, hpos, hHeight⟩ := (hu j j.2).1 f
    fin_cases a
    · exact value_coordinate_bounds hk hq1 hpos hHeight hQLog hJpos.le
    · exact power_coordinate_bounds hk hq1 hι hL hJpos.le hr hI hQk hQ (fun l => (hz l).1) hUBound hpos
    · exact remainder_coordinate_bounds hk hq1 hpos hHeight hη hJpos.le _
    · exact quotient_coordinate_bounds hk hq1 hpos hJpos.le hL hr hη

end RationalAbcReading.UniformTransfer
