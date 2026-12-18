/- Reading edition
Establishes height and coefficient-norm monotonicity and reduces weighted value bounds
to an auxiliary construction and uniform prime selection. The cubic identity
4H³ − G² = 27·Disc·F² gives a bound on covariant values. The last step assumes
CubicSyzygyImpliesRootApproximation to pass from that bound to root approximation.
-/

import P.Roth.A.AuxiliaryPolynomialReductions
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.PrimeSelection.U.UniformSelectionStatement

section

noncomputable section
namespace ArithBounds.WeightedRothBounds
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_binaryPolyCoeffL1Norm_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (binaryPolyCoeffL1Norm Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [binaryPolyCoeffL1Norm, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold binaryPolyCoeffL1Norm
    exact h1.trans
        (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem weightedPointHeight_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weightedPointHeight a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem weightedValueLowerBound_of_exponent_le {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β)
    (hC0_one_le : 1 ≤ C0)
    (hC1_nonneg : 0 ≤ C1) (h : WeightedValueLowerBound a b δ β' C0 C1 Φ) : WeightedValueLowerBound a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_binaryPolyCoeffL1Norm_nonneg Φ
  have hLogHeight_one_le : 1 ≤ Real.log (weightedPointHeight a b x y) := le_trans (by nlinarith [mul_nonneg hC1_nonneg hL]) hX
  have hpos : 0 < weightedPointHeight a b x y := by
    rcases (weightedPointHeight_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hLogHeight_one_le; linarith
  have hX1 : 1 ≤ weightedPointHeight a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem perFormWeightedValueBound_of_effective (h : EffectiveWeightedValueBound) : PerFormWeightedValueBound := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (binaryPolyCoeffL1Norm Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem exists_ternaryPrimeSelectionBound_of_existsSelectionBound (hC : UniformSelection.Core.ExistsSelectionBound) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, PrimeSelectionVanishing (Fin 3) Unit Unit 2 1 k J₀ Q :=
  hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
    (by omega)

theorem effectiveWeightedValueBound_of_auxiliaryConstruction (hP : AuxiliaryParametersAchievable) (hL : AuxiliaryConstructionImpliesWeightedBound)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, PrimeSelectionVanishing (Fin 3) Unit Unit 2 1 k J₀ Q) : EffectiveWeightedValueBound := by
  intro a b δ β hβ hBeta_le_gap
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => weightedValueLowerBound_of_exponent_le hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.weightSumLtDegree⟩ hd⟩

theorem weightedValueLowerBound_of_uniformIntegerVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : AuxiliaryParametersAchievable) (hL : AuxiliaryConstructionImpliesWeightedBound)
    {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - weightedDysonLoss a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : WeightedFormHypotheses a b δ Φ) :
    WeightedValueLowerBound a b δ (1 / ((n : ℝ) + 1)) (weightedConstantC0FromBound B a b δ n) (weightedConstantC1FromBound B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.weightSumLtDegree hn
  have hOrder_three_le : 3 ≤ auxiliaryOrderParameter δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (auxiliaryOrderParameter δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
        (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.weightSumLtDegree hG hN hC Φ hΦ
  simpa [weightedConstantC0FromBound, weightedConstantC1FromBound] using this

theorem weightedValueBoundWithConstants_of_uniformIntegerVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : AuxiliaryParametersAchievable)
    (hL : AuxiliaryConstructionImpliesWeightedBound) : WeightedValueBoundWithConstants (weightedConstantC0FromBound B) (weightedConstantC1FromBound B) :=
  fun _ _ _ _ hn Φ hΦ => weightedValueLowerBound_of_uniformIntegerVanishing hB hP hL hn Φ hΦ

theorem computable_auxiliaryOrderParameter_quad : Computable fun q : ℕ × ℕ × ℕ × ℕ => auxiliaryOrderParameter q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computable_nat_pow (computable_nat_add (computable_nat_add hδ (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) hδ) (computable_nat_const 4)) (computable_nat_add hn (computable_nat_const 1)))) (computable_nat_const 2))
      (computable_nat_const 8)

theorem computable_auxiliaryOrderParameter_pair : Computable fun q : ℕ × ℕ => auxiliaryOrderParameter q.1 q.2 :=
  computable_nat_pow (computable_nat_add (computable_nat_add Computable.fst (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) Computable.fst) (computable_nat_const 4))
    (computable_nat_add Computable.snd (computable_nat_const 1)))) (computable_nat_const 2)) (computable_nat_const 8)

theorem computableWeightedValueBound_of_constants {B : ℕ → ℕ} (hBComputable : Computable B) (h : WeightedValueBoundWithConstants (weightedConstantC0FromBound B) (weightedConstantC1FromBound B)) : ComputableWeightedValueBound := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => weightedConstantC0FromBound B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_nat_add
      (hBComputable.comp computable_auxiliaryOrderParameter_quad) (computable_nat_const 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => weightedConstantC1FromBound B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_nat_add
      (hBComputable.comp computable_auxiliaryOrderParameter_quad) (computable_nat_const 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem computableFormAndDysonBounds_of_constants {B : ℕ → ℕ} (hBComputable : Computable B)
    (h : FormAndDysonBoundsWithConstants (homogeneousConstantC0FromWeighted (weightedConstantC0FromBound B)) (homogeneousConstantC1FromWeighted (weightedConstantC1FromBound B))) : ComputableFormAndDysonBounds := by
  have c0 : Computable fun q : ℕ × ℕ => homogeneousConstantC0FromWeighted (weightedConstantC0FromBound B) q.1 q.2 :=
    computable_nat_add (computable_nat_add (computable_nat_add (hBComputable.comp computable_auxiliaryOrderParameter_pair) (computable_nat_const 1)) (computable_nat_mul (computable_nat_mul (computable_nat_const 4) Computable.fst)
        (computable_nat_add Computable.snd (computable_nat_const 1))))
      (computable_nat_const 4)
  have c1 : Computable fun q : ℕ × ℕ => homogeneousConstantC1FromWeighted (weightedConstantC1FromBound B) q.1 q.2 :=
    computable_nat_add (computable_nat_add (hBComputable.comp computable_auxiliaryOrderParameter_pair) (computable_nat_const 1))
        (computable_nat_mul (computable_nat_mul (computable_nat_const 4) (computable_nat_add Computable.fst (computable_nat_const 1)))
      (computable_nat_add Computable.snd (computable_nat_const 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem six_sub_two_mul_cubicApproximationExponent (β : ℝ) : 6 - 2 * cubicApproximationExponent β = 6 - Real.sqrt 30 - β := by
  unfold cubicApproximationExponent
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  linarith

theorem cubicSyzygyValueBound_of_mordellDifferenceBound {β heightBound : ℝ} (hX : MordellDifferenceBound β heightBound) : CubicSyzygyValueBound β heightBound := by
  intro c x y hD hF hLargeHeight
  have hs := binaryCubic_covariant_syzygy c x y
  have hHessianJacobianNe : 4 * binaryCubicHessian c x y ^ 3 ≠ binaryCubicJacobianCovariant c x y ^ 2 := by
    intro he
    have h0 : 27 * binaryCubicDiscriminant c * evalBinaryCubic c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (binaryCubicHessian c x y) (binaryCubicJacobianCovariant c x y)).2 hHessianJacobianNe hLargeHeight
  have e2 : ((4 * binaryCubicHessian c x y ^ 3 - binaryCubicJacobianCovariant c x y ^ 2 : ℤ) : ℝ) = 27 * (binaryCubicDiscriminant c : ℝ) *
      (evalBinaryCubic c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [six_sub_two_mul_cubicApproximationExponent]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (evalBinaryCubic c x y : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem effectiveCubicSyzygyValueBound_of_effectiveMordell (h : EffectiveMordellDifferenceBound) : EffectiveCubicSyzygyValueBound :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => cubicSyzygyValueBound_of_mordellDifferenceBound hX

theorem cubicBoundsWithThresholds_of_mordellThresholds {heightBound : ℕ → ℕ} (hH : MordellDifferenceBoundWithThresholds heightBound)
    (hRootApprox : CubicSyzygyImpliesRootApproximation) : CubicBoundsWithThresholds heightBound ∧ CubicRootApproximationMahlerWithThresholds heightBound := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := cubicSyzygyValueBound_of_mordellDifferenceBound (hH n hn)
    exact ⟨hf, (hRootApprox _ _ (by positivity) hn hf).1⟩
  · exact (hRootApprox _ _ (by positivity) hn (cubicSyzygyValueBound_of_mordellDifferenceBound (hH n hn))).2

theorem effectiveCubicRootApproximation_of_syzygyBound (h : EffectiveCubicSyzygyValueBound) (hRootApprox : CubicSyzygyImpliesRootApproximation) : EffectiveCubicRootApproximation ∧ EffectiveCubicRootApproximationMahler :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun heightBound hX => (hRootApprox β heightBound hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun heightBound hX => (hRootApprox β heightBound hβ hβ' hX).2⟩

end ArithBounds.WeightedRothBounds
