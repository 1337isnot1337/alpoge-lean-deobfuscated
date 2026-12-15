/- Reading edition
Combines coefficient and height estimates to construct integral coordinates for a curve
point with explicit bounds and nonvanishing conditions on the coordinates and
discriminant.
-/

import P.ExplicitBounds.H.HouseBoundsForIntegralCurveLifts
import P.ExplicitBounds.S.SmallIntegralFractionCoordinates
import P.ExplicitBounds.H.HouseAndEmbeddingNormEstimates
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D

def cubicConstant (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem le_cubicConstant (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ cubicConstant a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ cubicConstant a N d ∧
    (d : ℝ) + 2 ≤ cubicConstant a N d ∧ (N : ℝ) + 1 ≤ cubicConstant a N d ∧
    (2 : ℝ) ≤ cubicConstant a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have hDLe : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have hNLe2 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (cubicConstant a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [cubicConstant]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at hDLe hNLe2 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem height_bound_of_coeff_le {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (hWitness : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem scaled_height_bound {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (hLamLe2 : Λ ≤ Y)
    (hNLe2 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have hOneLeAY : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem bezout_equation_total_degree_le {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem house_bezout_equation_coeff_le {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have hHouseMul : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (house_sub_le _ _).trans ?_
  linarith [house_sub_le (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    hHouseMul 3 0, hHouseMul 4 2]

theorem exists_bounded_integral_coordinates :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      WeightedMonicFormOverRing a N poly4 →
      (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      (mapToField poly4).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (curveRelations poly4 m0 i).totalDegree ≤ curveSelectionDegreeBound a N d ∧
          (∀ m, Real.log (max 1 (house (((curveRelations poly4 m0 i).coeff m : 𝓞 F) : F))) ≤
            cubicConstant a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (curveRelations poly4 m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          cubicConstant a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          fiveVariableWeights a l *
            (StatementData.ht t' + cubicConstant a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (StatementData.ht t' - cubicConstant a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z 0)) ∧
        ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (StatementData.ht t' + cubicConstant a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 := by
  intro a N d F _ _ hd poly4 s' t' Λ hΛ ha hN hG hc _ h₁ hBound ht
  subst hd
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hLogDiscLe : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hLamLe2 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hRegLe : HeightElimination.onePlusLogAbsDiscriminant F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold HeightElimination.onePlusLogAbsDiscriminant; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at hLogDiscLe hLamLe2 hRegLe ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨hKDef, hKBound, hRankAddTwoLeK, hPowMem, hTwoLeK⟩ := le_cubicConstant a N (finrank ℚ F) ha
  generalize (cubicConstant a N (finrank ℚ F) : ℝ) = K at hKDef hKBound hRankAddTwoLeK hPowMem hTwoLeK ⊢
  have hTwoYLeKY : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right hTwoLeK (by linarith)
  have hRankAddTwoYLe : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right hRankAddTwoLeK (by linarith)
  have hh : 0 ≤ StatementData.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, hLogX, hLogNonneg, -, hMulX, hm⟩ :=
    NumberFieldReduction2.exists_bounded_fraction_coordinates t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize StatementData.ht t' = h at hh hLogX hLogNonneg hMulX ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_log_house x).trans (Real.exp_le_exp.2 (by linarith))
  have hHouseZ : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_log_house z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have hHouseNorm : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left hRegLe hFinrankNonneg))
  have hN1 := NumberFieldBounds.one_le_abs_norm_of_ne_zero hx
  have hNormLower : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ hMulX)
    nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeOne hFinrankNonneg]
  obtain ⟨u₁, hU1, hrel, hu₂, hu₁⟩ :=
    exists_bounded_integral_coordinates2 x z _ hx hh hLogDiscLe hxh hHouseZ hHouseNorm hNormLower (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := exists_integral_scaled_root_house_le hG (by omega) hc hBound x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) hHouseZ
  have hANLe : a * N ≤ curveSelectionDegreeBound a N (finrank ℚ F) := by
    have : a * N ≤ relationWeightCutoff a N := by
      unfold relationWeightCutoff
      nlinarith [Nat.zero_le (witnessWeightBound a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hTwoLe : 2 ≤ curveSelectionDegreeBound a N (finrank ℚ F) := le_trans (by nlinarith) hANLe
  have hNormEq : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = NumberFieldReduction2.logNorm2 x := by
    rw [ArithmeticCore.integerLogHeight, NumberFieldReduction2.logNorm2, max_eq_right hN1]
  have hCoeffHouse : ∀ i m, house (((poly4.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, hU1], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(totalDegree_jointPolynomial_le ha hG).trans hANLe,
        fun m => ?_, by simpa [curveRelations, eval_jointPolynomial]⟩
      have hb : house (((fiveVariableEmbedding poly4).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (house_curve_polynomial_coeff_le hG (Real.exp_pos Λ).le hCoeffHouse m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_house_le_of_house_le_exp2 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right hPowMem (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(bezout_equation_total_degree_le _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((curveRelations poly4 (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (house_bezout_equation_coeff_le _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (log_house_le_of_house_le_exp2 _ (by positivity) hb).trans ?_
        linarith
      · simp [curveRelations]
        linear_combination -hrel
  · refine (log_house_le_of_house_le_exp2 _ (by positivity) hHouseNorm).trans ?_
    linarith
  · fin_cases l
    · change HeightElimination.logHouse x ≤ 1 * _
      linarith
    · change HeightElimination.logHouse y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (log_house_le_of_house_le_exp2 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact scaled_height_bound ha' hY hLamLe2 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) hKDef
    · change HeightElimination.logHouse z ≤ 1 * _
      linarith
    · exact height_bound_of_coeff_le (by linarith) hKBound (log_house_le_of_house_le_exp2 _ (by positivity) hu₁)
    · exact height_bound_of_coeff_le (by linarith) (by linarith) (log_house_le_of_house_le_exp2 _ (by positivity) hu₂)
  · change _ ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ x)
    rw [hNormEq]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hFinrankNonneg) hMulX
  · change ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤ _
    rw [hNormEq]
    exact (NumberFieldReduction2.logAbsNorm_bounds x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) hFinrankNonneg)
  · simpa [hzx, mul_comm] using discriminant_eval_scaled_ne_zero (of_integral3 hG) (by exact_mod_cast hx) h₁

end ArithBounds.Curves2
