/- Reading edition
Bounds coefficient houses after shearing and scaling a binary form and establishes
integrality when the scaling factor clears the original denominators.
-/

import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D ArithmeticCore.D.WittFiltrationCriterion ArithmeticCore.D.TranscendenceBasisAlgSize

variable {F : Type} [Field F] [NumberField F]

theorem coeff_house_sum_shear_scale_le (p : BinaryPolynomial F) (m : F) (j c : ℕ) :
    coeffHouseSum2 (MvPolynomial.C (m ^ c) * shearScale m (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [scaled_shear_scale_eq_sum]
  refine (coeff_house_sum_finset_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (coeff_house_sum_mul_le2 _ _).trans ?_
  rw [MvPolynomial.C_apply, coeff_house_sum_monomial]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (coeff_house_sum_mul_le2 _ _).trans ?_
  have h1 := (coeff_house_sum_pow_le2 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (coeff_house_sum_nonneg _) (coeff_house_sum_linear_shift_le j) _)
  have h2 : coeffHouseSum2 ((MvPolynomial.X 1 : BinaryPolynomial F) ^ e 1) ≤ 1 :=
    (coeff_house_sum_pow_le2 _ _).trans (by rw [coeff_house_sum_X, one_pow])
  calc coeffHouseSum2 ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        coeffHouseSum2 ((MvPolynomial.X 1 : BinaryPolynomial F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (coeff_house_sum_nonneg _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem shear_scale_integral_of_coeffs (p : BinaryPolynomial F) (m : 𝓞 F) (j c : ℕ)
    (hint : ∀ e ∈ p.support, (m : F) * p.coeff e ∈ (algebraMap (𝓞 F) F).range)
    (hpos : ∀ e ∈ p.support, 1 ≤ e 0 + e 1 + c) :
    MvPolynomial.C ((m : F) ^ c) * shearScale (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [scaled_shear_scale_eq_sum]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := RingHom.mem_range.1 (hint e he)
    obtain ⟨k, hk⟩ : ∃ k, e 0 + e 1 + c = k + 1 := ⟨e 0 + e 1 + c - 1, by have := hpos e he; omega⟩
    refine ⟨MvPolynomial.C (y * m ^ k), ?_⟩
    rw [MvPolynomial.map_C, map_mul, map_pow, hy, hk, pow_succ]
    congr 1
    change (m : F) * p.coeff e * (m : F) ^ k = p.coeff e * ((m : F) ^ k * (m : F))
    ring
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem log_house_shear_scale_coeff_le {p : BinaryPolynomial F} {n : ℕ} (hp : p.IsHomogeneous n) (m : F) (j c : ℕ)
    (hnc : 1 ≤ n + c) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hm : Real.log (max 1 (house m)) ≤ B)
    (hCoeffLog2 : ∀ e, Real.log (max 1 (house (m * p.coeff e))) ≤ B) (hj : Real.log (1 + j) ≤ ℓ) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C (m ^ c) * shearScale m (j : F) p).coeff e'))) ≤
      n + (n + c) * B + n * ℓ := by
  have hHouseLe : house m ≤ Real.exp B := house_le_exp_of_log_max_le hm
  have hExpBound25 : 1 + (j : ℝ) ≤ Real.exp ℓ := (Real.log_le_iff_le_exp (by positivity)).1 hj
  have hTermBound : ∀ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((n + c) * B + n * ℓ) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [weight_one_fin_two] at hw
    rw [hw]
    obtain ⟨k, hk⟩ : ∃ k, n + c = k + 1 := ⟨n + c - 1, by omega⟩
    have h1 : house (p.coeff e * m ^ (n + c)) ≤ Real.exp B ^ (n + c) := by
      rw [hk, pow_succ, pow_succ, show p.coeff e * (m ^ k * m) = (m * p.coeff e) * m ^ k by ring]
      calc house ((m * p.coeff e) * m ^ k) ≤ house (m * p.coeff e) * house (m ^ k) := house_mul_le _ _
        _ ≤ Real.exp B * Real.exp B ^ k :=
            mul_le_mul (house_le_exp_of_log_max_le (hCoeffLog2 e)) ((house_pow _ _).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hHouseLe _)) (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp B ^ k * Real.exp B := mul_comm _ _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ e 0 := pow_le_pow_left₀ (by positivity) hExpBound25 _
        _ ≤ Real.exp ℓ ^ n := pow_le_pow_right₀ (Real.one_le_exp hℓ) (by omega)
    calc house (p.coeff e * m ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ Real.exp B ^ (n + c) * Real.exp ℓ ^ n := mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = Real.exp ((n + c) * B + n * ℓ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := coeff_house_sum_shear_scale_le p m j c
  have hcard := support_card_le_of_homogeneous hp
  have hT : 0 ≤ (n : ℝ) + (n + c) * B + n * ℓ := by positivity
  refine log_max_one_house_le_of_house_le_exp hT ?_
  refine (house_coeff_le_coeff_house_sum _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((n + c) * B + n * ℓ) := Finset.sum_le_sum hTermBound
    _ = p.support.card * Real.exp ((n + c) * B + n * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((n + c) * B + n * ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (n + c) * B + n * ℓ) := by rw [← Real.exp_add]; ring_nf

end ArithmeticCore.NumberFields
