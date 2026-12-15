/- Reading edition
Bounds the norm of a weight two cusp form using its Fourier coefficient bounds, geometric
sums and a logarithmic estimate for the divisor generating series.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma one_mem_gamma_zero_strict_periods (M : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
  · exact AddSubgroup.mem_zmultiples 1
  · exact Gamma0_mem.mpr (by simp [ModularGroup.T])

private lemma rpow_le_div_rpow_mul_exp {b x n : ℝ} (hb : 0 < b) (hx : 0 < x) (hn : 0 ≤ n) :
    n ^ b ≤ (b / x) ^ b * exp (n * x) := by
  have h1 : n * x / b ≤ exp (n * x / b) := by linarith [add_one_le_exp (n * x / b)]
  have h2 : (n * x / b) ^ b ≤ exp (n * x) := by
    calc (n * x / b) ^ b ≤ exp (n * x / b) ^ b :=
          rpow_le_rpow (by positivity) h1 hb.le
      _ = exp (n * x) := by rw [← exp_mul, div_mul_cancel₀ _ hb.ne']
  calc n ^ b = (b / x) ^ b * (n * x / b) ^ b := by
        rw [← mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
    _ ≤ (b / x) ^ b * exp (n * x) := by gcongr

private lemma divisor_sum_le_product_sum {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n.divisors.card : ℝ) * p ^ n ≤
      ∑ y ∈ Finset.range N ×ˢ Finset.range N, p ^ ((y.1 + 1) * (y.2 + 1)) := by
  classical
  set S := (Finset.range N).sigma fun n => n.divisors with hS
  have hmem : ∀ x ∈ S, x.2 ∣ x.1 ∧ x.1 ≠ 0 ∧ x.1 < N := by
    intro x hx
    rw [hS, Finset.mem_sigma, Finset.mem_range, Nat.mem_divisors] at hx
    exact ⟨hx.2.1, hx.2.2, hx.1⟩
  have hpos : ∀ x ∈ S, 0 < x.2 ∧ 0 < x.1 / x.2 := by
    intro x hx
    obtain ⟨hdvd, hSecondNe4, -⟩ := hmem x hx
    have hSecondPos4 : 0 < x.2 :=
      Nat.pos_of_ne_zero fun h => hSecondNe4 (by rw [h] at hdvd; exact zero_dvd_iff.mp hdvd)
    exact ⟨hSecondPos4, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hSecondNe4) hdvd) hSecondPos4⟩
  set g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2 - 1, x.1 / x.2 - 1) with hg
  have h1 : ∑ n ∈ Finset.range N, (n.divisors.card : ℝ) * p ^ n = ∑ x ∈ S, p ^ x.1 := by
    rw [hS, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  have h2 : ∑ x ∈ S, p ^ x.1 = ∑ x ∈ S, p ^ (((g x).1 + 1) * ((g x).2 + 1)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hSecondPos4, hxPos⟩ := hpos x hx
    simp only [hg]
    rw [Nat.sub_add_cancel hSecondPos4, Nat.sub_add_cancel hxPos, Nat.mul_div_cancel' (hmem x hx).1]
  have hinj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y := by
    intro x hx y hy hxy
    simp only [hg, Prod.mk.injEq] at hxy
    obtain ⟨hx0, hxq⟩ := hpos x hx
    obtain ⟨hy0, hyPos⟩ := hpos y hy
    have hd : x.2 = y.2 := by omega
    have hq : x.1 / x.2 = y.1 / y.2 := by omega
    have hn : x.1 = y.1 := by
      calc x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' (hmem x hx).1).symm
        _ = y.2 * (y.1 / y.2) := by rw [hq, hd]
        _ = y.1 := Nat.mul_div_cancel' (hmem y hy).1
    exact Sigma.ext hn (heq_of_eq hd)
  have h3 : ∑ x ∈ S, p ^ (((g x).1 + 1) * ((g x).2 + 1)) =
      ∑ y ∈ S.image g, p ^ ((y.1 + 1) * (y.2 + 1)) :=
    (Finset.sum_image (f := fun y : ℕ × ℕ => p ^ ((y.1 + 1) * (y.2 + 1))) hinj).symm
  rw [h1, h2, h3]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hp _
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hdvd, hSecondNe4, hN⟩ := hmem x hx
  have hle : x.2 ≤ x.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hSecondNe4) hdvd
  have hDivLe : x.1 / x.2 ≤ x.1 := Nat.div_le_self _ _
  simp only [hg, Finset.mem_product, Finset.mem_range]
  omega

private lemma sum_geometric_succ_le_div {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, x ^ (m + 1) ≤ x / (1 - x) := by
  have hs : ∑ m ∈ Finset.range N, x ^ m ≤ (1 - x)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun i _ => pow_nonneg h0 i)
  calc ∑ m ∈ Finset.range N, x ^ (m + 1) = x * ∑ m ∈ Finset.range N, x ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ x * (1 - x)⁻¹ := by gcongr
    _ = x / (1 - x) := by rw [div_eq_mul_inv]

private lemma exp_ratio_le_half_exp_div {w : ℝ} (hw : 0 < w) :
    exp (-w) / (1 - exp (-w)) ≤ exp (-(w / 2)) / w := by
  set h := exp (-(w / 2)) with hh
  have hpos : 0 < h := exp_pos _
  have hsq : exp (-w) = h ^ 2 := by rw [hh, ← exp_nat_mul]; congr 1; push_cast; ring
  have hExpMul : exp (w / 2) * h = 1 := by rw [hh, ← exp_add]; simp
  have hlt : h < 1 := by rw [hh]; exact exp_lt_one_iff.mpr (by linarith)
  have hSinhGe : w / 2 ≤ sinh (w / 2) := self_le_sinh_iff.mpr (by linarith)
  rw [sinh_eq] at hSinhGe
  have hWH : w * h ≤ 1 - h ^ 2 := by nlinarith
  rw [hsq, div_le_div_iff₀ (by nlinarith) hw]
  nlinarith

private lemma sum_pow_div_le_neg_log {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ a ∈ Finset.range N, r ^ (a + 1) / ((a : ℝ) + 1) ≤ -log (1 - r) :=
  sum_le_hasSum _ (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1))

private lemma neg_log_one_sub_exp_le2 {v : ℝ} (hWitness : 0 < v) :
    -log (1 - exp (-v)) ≤ log (1 + 1 / v) := by
  have he : exp (-v) ≤ 1 / (1 + v) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp v])
  have hExpLower : v / (1 + v) ≤ 1 - exp (-v) := by
    have : 1 - 1 / (1 + v) = v / (1 + v) := by field_simp; ring
    linarith
  have hpos : 0 < v / (1 + v) := by positivity
  rw [← log_inv]
  apply log_le_log (inv_pos.mpr (hpos.trans_le hExpLower))
  calc (1 - exp (-v))⁻¹ ≤ (v / (1 + v))⁻¹ := inv_anti₀ hpos hExpLower
    _ = 1 + 1 / v := by field_simp; ring

private lemma divisor_exp_sum_le_log {Y : ℝ} (hY : 0 < Y) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n.divisors.card : ℝ) * exp (-(π * Y)) ^ n ≤
      1 / (π * Y) * log (1 + 2 / (π * Y)) := by
  have hPiY : 0 < π * Y := mul_pos pi_pos hY
  set p := exp (-(π * Y)) with hp
  set r := exp (-(π * Y / 2)) with hr
  have hp0 : 0 ≤ p := (exp_pos _).le
  have hTermBound25 : ∀ a : ℕ, p ^ (a + 1) / (1 - p ^ (a + 1)) ≤
      1 / (π * Y) * (r ^ (a + 1) / ((a : ℝ) + 1)) := by
    intro a
    have hw : 0 < ((a : ℝ) + 1) * (π * Y) := by positivity
    have e1 : p ^ (a + 1) = exp (-(((a : ℝ) + 1) * (π * Y))) := by
      rw [hp, ← exp_nat_mul]; congr 1; push_cast; ring
    have e2 : r ^ (a + 1) = exp (-(((a : ℝ) + 1) * (π * Y) / 2)) := by
      rw [hr, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2]
    calc _ ≤ exp (-(((a : ℝ) + 1) * (π * Y) / 2)) / (((a : ℝ) + 1) * (π * Y)) :=
          exp_ratio_le_half_exp_div hw
      _ = _ := by field_simp
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact exp_lt_one_iff.mpr (by linarith)
  calc ∑ n ∈ Finset.range N, (n.divisors.card : ℝ) * p ^ n
      ≤ ∑ y ∈ Finset.range N ×ˢ Finset.range N, p ^ ((y.1 + 1) * (y.2 + 1)) :=
        divisor_sum_le_product_sum hp0 N
    _ = ∑ a ∈ Finset.range N, ∑ m ∈ Finset.range N, (p ^ (a + 1)) ^ (m + 1) := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by rw [pow_mul]
    _ ≤ ∑ a ∈ Finset.range N, p ^ (a + 1) / (1 - p ^ (a + 1)) := by
        refine Finset.sum_le_sum fun a _ => sum_geometric_succ_le_div (pow_nonneg hp0 _) ?_ N
        exact pow_lt_one₀ hp0 (by rw [hp]; exact exp_lt_one_iff.mpr (by linarith)) (by omega)
    _ ≤ ∑ a ∈ Finset.range N, 1 / (π * Y) * (r ^ (a + 1) / ((a : ℝ) + 1)) :=
        Finset.sum_le_sum fun a _ => hTermBound25 a
    _ = 1 / (π * Y) * ∑ a ∈ Finset.range N, r ^ (a + 1) / ((a : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 1 / (π * Y) * -log (1 - r) := by
        gcongr; exact sum_pow_div_le_neg_log hr0 hr1 N
    _ ≤ 1 / (π * Y) * log (1 + 2 / (π * Y)) := by
        gcongr
        have h := neg_log_one_sub_exp_le2 (v := π * Y / 2) (by positivity)
        rwa [show 1 / (π * Y / 2) = 2 / (π * Y) by field_simp] at h

theorem cusp_form_norm_le_im_rpow_log {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (ha : satisfiesDivisorSqrtBound a) (τ : ℍ) :
    ‖f τ‖ ≤ τ.im ^ (-(3 / 2) : ℝ) * log (1 + 1 / τ.im) := by
  have hY := τ.im_pos
  set Y := τ.im with hYDef
  have hPiY : 0 < π * Y := mul_pos pi_pos hY
  have : Fact (IsCusp OnePoint.infty ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_gamma_zero_strict_periods M)⟩
  have hsum := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_gamma_zero_strict_periods M) τ
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simp only [hf'] at hsum
  set p := exp (-(π * Y)) with hp
  set C := ((1 / 2 : ℝ) / (π * Y)) ^ (1 / 2 : ℝ) with hC
  have hCNonneg : 0 ≤ C := by positivity
  have hTermBound25 : ∀ n : ℕ, ‖(a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ ≤
      C * ((n.divisors.card : ℝ) * p ^ n) := by
    intro n
    rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, Complex.norm_intCast]
    have hq : exp (-2 * π * (τ : ℂ).im / 1) ^ n = p ^ n * p ^ n := by
      rw [← mul_pow, hp, ← exp_add]
      congr 2
      rw [UpperHalfPlane.coe_im, div_one]
      ring
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) ≤ C * exp (n * (π * Y)) :=
      rpow_le_div_rpow_mul_exp (by norm_num) hPiY (Nat.cast_nonneg n)
    have hExpPow : exp (n * (π * Y)) * p ^ n = 1 := by
      rw [hp, ← exp_nat_mul, ← exp_add]; simp
    rw [hq]
    calc |(a n : ℝ)| * (p ^ n * p ^ n)
        ≤ ((n.divisors.card : ℝ) * √(n : ℝ)) * (p ^ n * p ^ n) := by gcongr; exact ha n
      _ ≤ ((n.divisors.card : ℝ) * (C * exp (n * (π * Y)))) * (p ^ n * p ^ n) := by
          rw [sqrt_eq_rpow]; gcongr
      _ = C * ((n.divisors.card : ℝ) * p ^ n) := by
          linear_combination (C * (n.divisors.card : ℝ) * p ^ n) * hExpPow
  have hPartialSum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      ‖(a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ ≤
        C * (1 / (π * Y) * log (1 + 2 / (π * Y))) := by
    intro N
    calc _ ≤ ∑ n ∈ Finset.range N, C * ((n.divisors.card : ℝ) * p ^ n) :=
          Finset.sum_le_sum fun n _ => hTermBound25 n
      _ = C * ∑ n ∈ Finset.range N, (n.divisors.card : ℝ) * p ^ n := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact divisor_exp_sum_le_log hY N
  have hsn : Summable fun n : ℕ => ‖(a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hPartialSum
  have hLogLe : log (1 + 2 / (π * Y)) ≤ log (1 + 1 / Y) := by
    apply log_le_log (by positivity)
    have : 2 / (π * Y) ≤ 1 / Y := by
      rw [div_le_div_iff₀ hPiY hY]; nlinarith [pi_gt_three]
    linarith
  have hLogNonneg : 0 ≤ log (1 + 2 / (π * Y)) :=
    log_nonneg (by linarith [show 0 ≤ 2 / (π * Y) by positivity])
  have hCLe : C ≤ Y ^ (-(1 / 2) : ℝ) := by
    rw [hC, rpow_neg hY.le, ← inv_rpow hY.le]
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hPiY, inv_mul_eq_div, le_div_iff₀ hY]
    nlinarith [pi_gt_three]
  have hInvLe : 1 / (π * Y) ≤ Y ^ (-1 : ℝ) := by
    rw [rpow_neg_one, one_div]
    exact inv_anti₀ hY (by nlinarith [pi_gt_three])
  have hsplit : Y ^ (-(3 / 2) : ℝ) = Y ^ (-(1 / 2) : ℝ) * Y ^ (-1 : ℝ) := by
    rw [← rpow_add hY]; norm_num
  calc ‖f τ‖ = ‖∑' n : ℕ, (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ := by
        rw [hsum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ C * (1 / (π * Y) * log (1 + 2 / (π * Y))) :=
        Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hPartialSum
    _ ≤ Y ^ (-(1 / 2) : ℝ) * (Y ^ (-1 : ℝ) * log (1 + 1 / Y)) := by
        gcongr
    _ = Y ^ (-(3 / 2) : ℝ) * log (1 + 1 / Y) := by rw [hsplit]; ring

end ArithmeticResults
