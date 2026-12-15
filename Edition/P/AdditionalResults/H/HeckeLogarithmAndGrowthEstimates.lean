/- Reading edition
Bounds positive logarithms of j-differences over Hecke representatives, including
exponentially weighted sums, and controls modular families through their products at a
bounded fundamental domain point.
-/

module
public import P.AdditionalResults.M.MatrixSubspacesAndModularProducts
public import P.Consequences.M.ModularCorollaryAssemblyChainPart2
public import P.Consequences.A.AuxiliaryFormSizeBound
import all P.Consequences.A.AuxiliaryFormSizeBound
import all P.Consequences.S.SecondCuspOrderExponentialEstimate

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p} {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p} {R : LevelSubspace p → ℍ → ℍ → ℂ}

open Finset
open scoped Classical

noncomputable def jHeckeLogDistance (τ w : ℍ) (x : ℕ × ℕ × ℕ) : ℝ := log⁺ ‖modularJ τ - modularJ (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖
def InTruncatedFundamentalDomain (w : ℍ) : Prop := w ∈ ModularGroup.fd ∧ w.im ≤ 2
variable {τ w : ℍ}

theorem hecke_pos_log_sum_le (hτ : InTruncatedFundamentalDomain τ) (h : InTruncatedFundamentalDomain w) {k : ℕ} (hkBound5 : 1 ≤ k) :
    ∑ x ∈ heckeRepresentatives k, jHeckeLogDistance τ w x ≤ 10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k)) := by
  obtain ⟨hw, hWeightAux4⟩ := h
  have hIndexJ := j_invariant_core_facts.1; have hS := j_invariant_core_facts.2.2.1; have hH := hecke_orbit_height_sum_bound
  have hPoint4 := hH k hkBound5 w hw hWeightAux4 (fun x => ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) (by
    intro x hx
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
    have hd : 0 < x.2.2 := by omega
    have hMapAux4 : 0 < ((x.1 * (w : ℂ) + x.2.1) / x.2.2).im := by
      have := w.im_pos
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
        coe_im, Complex.natCast_im, zero_mul, add_zero]
      positivity
    rw [ofComplex_apply_of_im_pos hMapAux4])
  have hx : ∀ x ∈ heckeRepresentatives k,
      log⁺ ‖modularJ τ - modularJ (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
        (log⁺ ‖modularJ τ‖ + 101) + 7 * orbitHeight (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) := by
    intro x _
    have h1 := Real.posLog_norm_add_le (modularJ τ)
      (-modularJ (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)))
    rw [norm_neg, ← sub_eq_add_neg] at h1
    linarith [logPos_j_le_orbit_height hIndexJ hS (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)),
      Real.log_two_lt_d9]
  have hsum := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have c1 : (#(heckeRepresentatives k) : ℝ) ≤ ArithmeticFunction.sigma 1 k := by
    refine Nat.cast_le.2 ((card_le_card_of_injOn (t := k.divisors.sigma range) (fun x => ⟨x.2.2, x.2.1⟩) (fun x a =>
      mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨Dvd.intro_left _ (mem_filter.1 a).2.1, by omega⟩, mem_range.2 (mem_filter.1 a).2.2⟩)
      fun ⟨a, b, d⟩ u ⟨a', b', d'⟩ v e => ?_).trans_eq (by simp [ArithmeticFunction.sigma_one_apply]))
    cases e
    rw [show a = a' from Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (mem_filter.1 u).2.2)
      ((mem_filter.1 u).2.1.trans (mem_filter.1 v).2.1.symm)]
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 hkBound5)))
  have finiteness_branch_of_auxiliary_results : log⁺ ‖modularJ τ‖ + 101 ≤ 217 := by nlinarith [(abs_le.1 (hS τ hτ.1)).2, pi_le_four, pi_pos, hτ.2]
  unfold jHeckeLogDistance
  linarith [mul_le_mul c1 finiteness_branch_of_auxiliary_results (add_nonneg posLog_nonneg (by norm_num)) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k)),
    (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k) : (0 : ℝ) ≤ _)]

theorem sum_exp_sigma_log_le {b : ℝ} (hb : 1 ≤ b) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) *
    (10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k))) ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) := by
  have h2 := weighted_sigma_log_sum_le b hb (M + 1)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.add_one_pos M), Ico_add_one_right_eq_Icc] at h2
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add] at h2
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem weighted_hecke_pos_log_sum_le (hτ : InTruncatedFundamentalDomain τ) (h : InTruncatedFundamentalDomain w) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) * ∑ x ∈ heckeRepresentatives k, jHeckeLogDistance τ w x ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) :=
  (sum_le_sum fun _ a => mul_le_mul_of_nonneg_left (hecke_pos_log_sum_le hτ h (mem_Icc.1 a).1) (exp_pos _).le).trans (sum_exp_sigma_log_le hb M)

theorem jHeckeLogDistance_nonneg (x) : 0 ≤ jHeckeLogDistance τ w x := posLog_nonneg

theorem sum_exp_posLog_of_dvd_le (hτ : InTruncatedFundamentalDomain τ) (h : InTruncatedFundamentalDomain w) (hL : 1 ≤ log p) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (if p ∣ k then exp (-(k : ℝ) / (p * b)) * ∑ x ∈ heckeRepresentatives k, jHeckeLogDistance τ w x else 0) ≤
      2 * p * (3 * log p) * (10 ^ 5 * (20 * b ^ 2 * log (2 * b))) := by
  have hp := (Fact.out : p.Prime)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  refine (sum_dvd_le_sum_multiples hp.pos M fun k => mul_nonneg (exp_pos _).le (sum_nonneg fun x _ => jHeckeLogDistance_nonneg x)).trans
    (((sum_le_sum fun k a => ?_).trans_eq (mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left (sum_exp_sigma_log_le hb M) (by positivity)))
  have k1_2 := (mem_Icc.1 a).1
  have c1 : ArithmeticFunction.sigma 1 (p * k) ≤ 2 * p * ArithmeticFunction.sigma 1 k := by
    simp only [ArithmeticFunction.sigma_one_apply]
    rw [Nat.divisors_mul, mul_def]
    refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
    rw [sum_product, ← sum_mul_sum, hp.sum_divisors]
    exact Nat.mul_le_mul_right _ (by have := hp.pos; omega)
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 k1_2)))
  have finiteness_branch_of_auxiliary_results : log (2 * (p * k : ℕ)) ≤ 3 * log p * log (2 * k) := by
    rw [Nat.cast_mul, mul_left_comm, log_mul p0.ne' (by positivity)]; nlinarith
  rw [show -((p * k : ℕ) : ℝ) / (p * b) = -k / b by push_cast; field_simp, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((hecke_pos_log_sum_le hτ h (Nat.mul_pos hp.pos k1_2)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul
    (Nat.cast_le.2 c1) finiteness_branch_of_auxiliary_results (by exact_mod_cast log_natCast_nonneg (2 * (p * k))) (Nat.cast_nonneg _)) (by norm_num)).trans_eq
    (by push_cast; ring))) (exp_pos _).le

theorem sum_exp_posLog_divisible_le (hτ : InTruncatedFundamentalDomain τ) (h : InTruncatedFundamentalDomain w) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ heckeRepresentatives k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, jHeckeLogDistance τ w x ≤ 10 ^ 5 * 20 := by
  have hp := (Fact.out : p.Prime).pos
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  refine le_trans (sum_le_sum fun k _ => ?_) ((sum_dvd_le_sum_multiples (pow_pos hp 2) M (g := fun k => exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ heckeRepresentatives k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, jHeckeLogDistance τ w x) fun k => mul_nonneg (exp_pos _).le
    (sum_nonneg fun x _ => jHeckeLogDistance_nonneg x)).trans ((sum_le_sum fun k hk => ?_).trans ((weighted_hecke_pos_log_sum_le hτ h le_rfl M).trans
    (by rw [mul_one (2 : ℝ)]; linarith [log_two_lt_d9]))))
  · split_ifs with e
    · rfl
    · rw [filter_false_of_mem fun x a (b : _ ∧ _ ∧ _) => e (by rw [← (mem_filter.1 a).2.1, sq]; exact mul_dvd_mul b.1 b.2.2),
        sum_empty, mul_zero]
  · rw [show -((p ^ 2 * k : ℕ) : ℝ) / p ^ 2 = -k / 1 by push_cast; field_simp]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (t := (heckeRepresentatives k).image fun x =>
      (p * x.1, p * x.2.1, p * x.2.2)) ?_ fun x _ _ => jHeckeLogDistance_nonneg x).trans ((sum_image_le_of_nonneg fun x _ => jHeckeLogDistance_nonneg x).trans_eq
      (sum_congr rfl fun x _ => ?_))) (exp_pos _).le
    · rintro ⟨a, b, d⟩ u
      simp only [heckeRepresentatives, mem_filter] at u
      obtain ⟨⟨-, u, v⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := u
      obtain rfl : a * d = k := Nat.eq_of_mul_eq_mul_left (pow_pos hp 2) (by rw [← u]; ring)
      have := Nat.lt_of_mul_lt_mul_left v
      have := Nat.le_mul_of_pos_right a (Nat.zero_lt_of_lt this)
      have := Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right (mem_Icc.1 hk).1)
      exact mem_image.2 ⟨(a, b, d), by simp [heckeRepresentatives]; omega, rfl⟩
    · simp only [jHeckeLogDistance, Nat.cast_mul, mul_assoc, ← mul_add, mul_div_mul_left _ _ p0]

theorem posLog_le_of_symmetric_family (hp : 37 ≤ p) (f : SL(2, ZMod p) → ℍ → ℂ) (a : ℕ) (h1 : ∀ g, MDiff (fun z => f g z * ModularForm.discriminant z ^ a) ∧
      IsBoundedAtImInfty fun z => f g z * ModularForm.discriminant z ^ a)
    (h2 : ∀ g (γ : SL(2, ℤ)) z, f g (γ • z) = f (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z) : ∃ w, InTruncatedFundamentalDomain w ∧ ∀ z,
      Fintype.card SL(2, ZMod p) * log⁺ ‖f 1 z‖ ≤
        log⁺ ‖∏ g, f g w‖ + Fintype.card SL(2, ZMod p) * (a * (10 ^ 16 * (log⁺ ‖modularJ z‖ + log p ^ 3))) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) ^ 3 := one_le_pow₀ (by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9])
  have hnorm : ∀ g (z : ℍ), ArithmeticResults.weightedNorm (6 * a : ℕ) (fun z => f g z * ModularForm.discriminant z ^ a) z =
      ‖f g z‖ * (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ a := fun φ z => by
    rw [ArithmeticResults.weightedNorm, rpow_natCast, norm_mul, norm_pow, mul_pow, pow_mul, mul_assoc]
  obtain ⟨w, hw, hb⟩ := weighted_norm_product_bound _ _ _ (6 * a : ℕ) ((p : ℝ) ^ 160) _ (fun g => (h1 g).1) (fun g => (h1 g).2)
    (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)) (Nat.ceil_pos.2 (by
      have := log_pos (one_lt_pow₀ (show (1 : ℝ) < p by linarith) (n := 160) (by norm_num))
      positivity)) (fun g γ z => by rw [hnorm, hnorm, disc_im_pow_invariant, h2]) (exists_many_lifts_bounded bounded_lift_count_lower_bound hp)
  obtain ⟨hw0, hw1, hWeightAux4⟩ := mem_fd_of_mem_ball_center hw
  refine ⟨w, ⟨hw0, hWeightAux4⟩, fun z => ?_⟩
  obtain ⟨γ, hτ⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← inv_mul_cancel (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ), ← h2, ← modular_j_smul_eq γ z]
  generalize γ • z = τ₂ at hτ
  generalize (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)⁻¹ = g
  have h1 := hb g τ₂
  have h3 := norm_comparison_error_le hp (Nat.cast_nonneg (6 * a))
  simp only [hnorm] at h1
  rw [prod_mul_distrib, prod_const, card_univ, ← norm_prod] at h1
  have hNonempty : 0 ≤ log⁺ ‖modularJ τ₂‖ := posLog_nonneg
  rcases le_total ‖f g τ₂‖ 1 with h0 | h0
  · rw [(posLog_eq_zero_iff _).2 (by rwa [abs_norm]), mul_zero]
    exact add_nonneg posLog_nonneg (by positivity)
  rw [posLog_eq_log (by rwa [abs_norm])]
  generalize ArithmeticResults.normComparisonError _ _ _ _ = E at h1 h3
  generalize Fintype.card SL(2, ZMod p) = G at h1
  have hy : 1 / 2 ≤ τ₂.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ, τ₂.im_pos]
  have hInd2 : ‖ModularForm.discriminant w‖ * w.im ^ 6 ≤ exp 255 := by
    have h2 : exp (-2 * π * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    calc _ ≤ (4 * 1 * 2 ^ 6 : ℝ) := by
          gcongr
          exact (discriminant_norm_le_four_mul_exp w (by linarith)).trans (by gcongr)
      _ ≤ exp 255 := by linarith [Real.add_one_le_exp 255]
  have hLow4 : exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ≤
      ‖ModularForm.discriminant τ₂‖ * τ₂.im ^ 6 := by
    rw [Real.exp_add, show 6 * log τ₂.im = log (τ₂.im ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos τ₂.im_pos 6), Real.exp_sub]
    gcongr
    refine le_trans ?_ (exp_div_four_le_discriminant_norm τ₂ hy)
    gcongr
    linarith [Real.add_one_le_exp 3]
  have h4 : |log τ₂.im| ≤ log τ₂.im + 2 := by
    have h5 := Real.log_le_log (by norm_num) hy
    rw [one_div, Real.log_inv] at h5
    exact abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
  have h5 := (abs_le.1 (j_invariant_core_facts.2.2.1 τ₂ hτ)).1
  have h6 : (exp (log ‖f g τ₂‖) * exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ^ a) ^ G ≤
      exp (log⁺ ‖∏ g, f g w‖) * (exp 255 ^ a) ^ G * exp (G * ((6 * a : ℕ) * |log τ₂.im| + E)) := by
    rw [exp_log (one_pos.trans_le h0)]
    refine le_trans (by gcongr) (h1.trans ?_)
    gcongr
    exact (le_exp_log _).trans (exp_le_exp.2 (le_max_right _ _))
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp] at h6
  push_cast at h3 h6
  have q : (0 : ℝ) ≤ G * a := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg G), mul_le_mul_of_nonneg_left h4 q, mul_le_mul_of_nonneg_left h5 q,
    mul_le_mul_of_nonneg_left hL q, mul_nonneg q hNonempty]

end LargeGaloisImages.E
