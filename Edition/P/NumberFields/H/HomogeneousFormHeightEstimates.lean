/- Reading edition
Collects support, derivative and homogeneity facts for polynomials in two variables over
integers of F and bounds logarithmic houses of evaluations, products and the
discriminant‑type resultant norm.
-/

import P.NumberFields.R.ResultantCoefficientHouseBounds
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm
import P.Arithmetic.B.BivariateAdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D

theorem support_card_le_of_isHomogeneous {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hIndexWeightEq : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := hIndexWeightEq m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := hIndexWeightEq m hm
          have h2 := hIndexWeightEq m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

theorem ringHom_eval_two_vars {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) ![x, z] P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id, h]

theorem derivative_coeff_eq {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

theorem homogeneousMonicForm_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) (φ : R →+* S) :
    HomogeneousMonicForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem derivative_coeff_isHomogeneous2 {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivative_coeff_eq]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero_of_large {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [derivative_coeff_eq, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

variable {F : Type} [Field F] [NumberField F]

theorem resultantNorm_derivative_isHomogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : HomogeneousMonicForm a N G) : (resultantNorm G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : WeightedMonicForm a N (chartTransform G) := by
    have h := homogeneousMonicForm_map hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := adjoin_root_norm_is_homogeneous hF (derivative_coeff_isHomogeneous2 hF) (derivative_coeff_eq_zero_of_large hF)
  have hResultantMap : normInAdjoinRoot (chartTransform G) (derivative (chartTransform G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (resultantNorm G (derivative G)) := by
    rw [map_bivariate_adjoin_root_norm _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [hResultantMap] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

theorem log_house_derivative_coeff_le {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG : HomogeneousMonicForm a N G) (hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative G).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [derivative_coeff_eq, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hc : ((((i : 𝓞 F) + 1) * (G.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
      push_cast
      rfl
    have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
      rw [house_intCast]
      push_cast
      exact abs_of_nonneg (by positivity)
    have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((G.coeff (i + 1)).coeff m : 𝓞 F) : F)
    rw [hk] at h1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
        ((i : ℝ) + 1) * max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
      max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
        (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    have hLogLe : Real.log ((i : ℝ) + 1) ≤ N := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
      have hiLe : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      linarith
    rw [hc]
    calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))))
        ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
          Real.log_le_log (by positivity) hmax
      _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Λ + N := by linarith [hs (i + 1) m]
  · have hz : (G.coeff (i + 1)).coeff m = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
      simp
    rw [hz, mul_zero, house_integral_zero, max_eq_left zero_le_one, Real.log_one]
    positivity

theorem log_house_resultantNorm_derivative_le {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG : HomogeneousMonicForm a N G) (hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((resultantNorm G (derivative G)).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + (Λ + N)) := by
  have hDerivDeg : (derivative G).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [hG.deg]; omega)
  have hDerivCoeffDeg : ∀ i, ((derivative G).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [derivative_coeff_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hG.coeff_total_degree_le (i + 1)
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact log_house_resultantNorm_coeff_le (by positivity) hG hDerivDeg hDerivCoeffDeg (fun i m => (hs i m).trans (by linarith))
    (log_house_derivative_coeff_le hΛ hG hs) m

theorem log_house_eval_homogeneous_le2 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have hHouseLe : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have hTermHouseLe : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hIndexWeightEq : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have hLNonneg36 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => hHouseLe (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hIndexWeightEq, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (hHouseLe (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hLNonneg36 0) _) (pow_le_pow_left₀ (house_nonneg _) (hLNonneg36 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hTermHouseLe).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_le_of_isHomogeneous hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hLNonneg36 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hLNonneg36)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

theorem log_house_mul_le10 (x y : 𝓞 F) :
    Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
      Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F))) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le3 x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_coe_nonneg y)
      (by positivity))

end ArithmeticCore.NumberFields
