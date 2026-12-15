/- Reading edition
Combines coefficient degree bounds and divisibility with nonarchimedean valuation
estimates to bound a specialized polynomial root’s order below by weighted negative
j-orders.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.M.MonicRootVanishingOrderBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial StatementData IsDedekindDomain NumberField

private lemma max_one_valuation_eq_exp_neg_min_order {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    max 1 (w.valuation L x) = WithZero.exp (-min 0 (projectiveVanishingOrder w x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  · have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    conv_lhs => rw [← WithZero.exp_log h0, ← WithZero.exp_zero]
    rw [projectiveVanishingOrder]
    rcases le_total 0 (WithZero.log (w.valuation L x)) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.2 h), min_eq_right (neg_nonpos.2 h), neg_neg]
    · rw [max_eq_left (WithZero.exp_le_exp.2 h), min_eq_left (neg_nonneg.2 h), neg_zero]

private lemma valuation_le_one_of_is_integral2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

private lemma eval_div_monic_eq_shift_coeff {K : Type*} [Field K] (c : K[X]) (x : K) (k : ℕ)
    (h : (X - C x) ^ k ∣ c) : (c /ₘ (X - C x) ^ k).eval x = (c.comp (X + C x)).coeff k := by
  have hm : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hc : c = (X - C x) ^ k * (c /ₘ (X - C x) ^ k) := by
    conv_lhs => rw [← modByMonic_add_div c ((X - C x) ^ k)]
    rw [(modByMonic_eq_zero_iff_dvd hm).2 h, zero_add]
  set q := c /ₘ (X - C x) ^ k
  rw [hc, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, eval_comp]

private lemma valuation_shift_coeff_le {L : Type} {R : Type*} [Field L] [NumberField L] [CommRing R]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (x₀ x₁ : L) (k : ℕ) :
    w.valuation L (((MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁)).coeff k) ≤
      WithZero.exp (-min 0 (projectiveVanishingOrder w x₀)) ^ a * WithZero.exp (-min 0 (projectiveVanishingOrder w x₁)) ^ a := by
  have hValPow : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (projectiveVanishingOrder w x)) ^ a := fun x n hn => by
    rw [← max_one_valuation_eq_exp_neg_min_order]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have hComp : (MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁) =
      ∑ d ∈ P.support, C (θ (P.coeff d) * x₀ ^ d 0) * (X + C x₁) ^ d 1 := by
    rw [MvPolynomial.eval₂_eq', ← coe_compRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
  rw [hComp, finsetSum_coeff]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * WithZero.exp (-min 0 (projectiveVanishingOrder w x₀)) ^ a *
        (WithZero.exp (-min 0 (projectiveVanishingOrder w x₁)) ^ a * 1) :=
        mul_le_mul' (mul_le_mul' (valuation_le_one_of_is_integral2 w (hθ _))
          (hValPow _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀)))
          (mul_le_mul' (hValPow _ _ ((Nat.sub_le _ _).trans
            ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
            (valuation_le_one_of_is_integral2 w (isIntegral_natCast _)))
    _ = _ := by rw [one_mul, mul_one]

private lemma order_lower_bound_of_valuation_le {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x₀ x₁ z : L) (a : ℕ)
    (h : w.valuation L z ≤
      WithZero.exp (-min 0 (projectiveVanishingOrder w x₀)) ^ a * WithZero.exp (-min 0 (projectiveVanishingOrder w x₁)) ^ a) :
    (a : ℝ) * (min 0 (projectiveVanishingOrder w x₀ : ℝ) + min 0 (projectiveVanishingOrder w x₁ : ℝ)) ≤ projectiveVanishingOrder w z := by
  set B : ℤ := a * (min 0 (projectiveVanishingOrder w x₀) + min 0 (projectiveVanishingOrder w x₁)) with hBDef
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have key : w.valuation L z ≤ WithZero.exp (-B) := by
    refine h.trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, hBDef]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have hBLe : B ≤ projectiveVanishingOrder w z := by
    by_cases h0 : w.valuation L z = 0
    · simpa [projectiveVanishingOrder, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [projectiveVanishingOrder]
      omega
  have hcast : (a : ℝ) * (min 0 (projectiveVanishingOrder w x₀ : ℝ) + min 0 (projectiveVanishingOrder w x₁ : ℝ)) = (B : ℝ) := by
    rw [hBDef]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast hBLe

theorem weighted_orders_le_leading_root_order {M : Type} [Field M] [NumberField M]
    (w : HeightOneSpectrum (𝓞 M)) {R' : Type*} [CommRing R'] (θ : R' →+* M)
    (hθ : ∀ x, IsIntegral ℤ (θ x)) (Q : Polynomial (MvPolynomial (Fin 2) R')) (hQ : Q.Monic)
    (A p : ℕ) (hDegBound49 : ∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
      (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p)
    (x₀ x₁ : M) (e : ℕ) (hDividesPower : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable θ Q x₀).coeff i)
    (y : M) (hy : (normalizedSpecialization2 (specializeFirstVariable θ Q x₀) x₁ e).IsRoot y) :
    weightedNegativeJOrders p A w x₀ x₁ ≤ projectiveVanishingOrder w y := by
  classical
  set S := specializeFirstVariable θ Q x₀ with hS
  have hSMonic : S.Monic := hQ.map _
  have hSDeg : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hSCoeff : ∀ i, S.coeff i = MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] (Q.coeff i) :=
    fun i => by rw [hS, specializeFirstVariable, coeff_map]; rfl
  set D := normalizedSpecialization2 S x₁ e with hD
  have hDCoeff : ∀ i ≤ Q.natDegree,
      D.coeff i = ((S.coeff i) /ₘ (X - C x₁) ^ ((Q.natDegree - i) * e)).eval x₁ := by
    intro i hi
    rw [hD, normalizedSpecialization2, finsetSum_coeff, Finset.sum_eq_single i, coeff_C_mul_X_pow, hSDeg]
    · simp
    · intro j _ hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    · intro hni
      exact absurd (Finset.mem_range.2 (by omega)) hni
  have hDDeg : D.natDegree = Q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hD, normalizedSpecialization2, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl
    · rw [hDCoeff _ le_rfl, Nat.sub_self, zero_mul, pow_zero, divByMonic_one, ← hSDeg,
        hSMonic.coeff_natDegree, eval_one]
      exact one_ne_zero
  have hDMonic : D.Monic := by
    rw [Monic, leadingCoeff, hDDeg, hDCoeff _ le_rfl, Nat.sub_self, zero_mul, pow_zero,
      divByMonic_one, ← hSDeg, hSMonic.coeff_natDegree, eval_one]
  have hsum : min 0 (projectiveVanishingOrder w x₀ : ℝ) + min 0 (projectiveVanishingOrder w x₁ : ℝ) ≤ 0 :=
    add_nonpos (min_le_left _ _) (min_le_left _ _)
  have hB : weightedNegativeJOrders p A w x₀ x₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  refine monic_root_vanishing_order_ge w D hDMonic _ hB ?_ y hy
  intro k hk
  rw [hDDeg] at hk ⊢
  rw [hDCoeff k hk.le, eval_div_monic_eq_shift_coeff _ _ _ (hDividesPower k), hSCoeff]
  have hle := order_lower_bound_of_valuation_le w x₀ x₁ _ _
    (valuation_shift_coeff_le w θ hθ (Q.coeff k) _ (hDegBound49 k).1 (hDegBound49 k).2 x₀ x₁
      ((Q.natDegree - k) * e))
  have ha : (((Q.natDegree - k) * A / p : ℕ) : ℝ) ≤ ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := (Q.natDegree - k) * A) (n := p)
    rw [mul_div_assoc']
    exact_mod_cast this
  calc ((Q.natDegree - k : ℕ) : ℝ) * weightedNegativeJOrders p A w x₀ x₁
      = ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) *
        (min 0 (projectiveVanishingOrder w x₀ : ℝ) + min 0 (projectiveVanishingOrder w x₁ : ℝ)) := by
        rw [weightedNegativeJOrders]
        ring
    _ ≤ (((Q.natDegree - k) * A / p : ℕ) : ℝ) *
        (min 0 (projectiveVanishingOrder w x₀ : ℝ) + min 0 (projectiveVanishingOrder w x₁ : ℝ)) :=
        mul_le_mul_of_nonpos_right ha hsum
    _ ≤ _ := hle

end ArithmeticResults.DegreeTheory
