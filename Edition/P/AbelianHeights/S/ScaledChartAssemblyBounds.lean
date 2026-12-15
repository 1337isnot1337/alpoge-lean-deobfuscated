/- Reading edition
Combines monotonicity of embedding bounds, integer log height estimates, prime-part
positivity and a coefficient assembly map to derive the final assembly statement from
scaled chart bounds.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AtlasAssembly AuxiliaryPointData

private lemma scaled_chart_bound_mono {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : AuxiliaryPointData 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.hasArchimedeanBounds C t y) :
    D.hasArchimedeanBounds C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, bMid, b₆, bLast⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (bLast φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, imported_bound_spec⟩ := bMid φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (imported_bound_spec v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, imported_bound_spec⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (imported_bound_spec f).trans h₁⟩

private lemma le_mul_of_le_coeff {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma integer_log_height_eq_log_of_pos2 {n : ℤ} (hn : 0 < n) : ArithmeticCore.integerLogHeight n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ArithmeticCore.integerLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma integer_log_height_le_of_abs_le_mul_exp {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    ArithmeticCore.integerLogHeight x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

private lemma prime_set_part_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < primeSetPart S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma stage_factor_zero_eq_num {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : AtlasAssembly 𝒞 d₀ d' → ℤ} (h : encodesRatioBezoutData d₀ d' X S ζ) : ζ (stageFactor 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def assembleChartCoeffs {𝒞 : Cone} {d₀ d' : ℕ} (denomA2 denomB2 numer2 : AtlasAssembly 𝒞 d₀ d' → ℤ)
    (coeffs18 : Fin 6 → ℤ) : AtlasAssembly 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => denomA2 (Sum.inl (true, l))
  | Sum.inl (false, l) => denomB2 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => numer2 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => coeffs18 i

theorem assembly_from_scaled_chart_bounds : AssemblyFromScaledChartBounds := by
  intro hCP hCOneExists hLeT hPIn hCFourExists hPLe hCAux hCardPlLeT hGInput hGAux hComponentsUnit 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨localChart, hChartBound⟩ := hCP 𝒞
  obtain ⟨C₁, hC₁⟩ := hCOneExists 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := hLeT 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) C₁ a₀ α
  obtain ⟨C₃, hCThree⟩ := hPIn 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, hCFour⟩ := hCFourExists 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, hCFive⟩ := hPLe 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, hCSix⟩ := hCAux 𝒞 g d (max (max (𝒞.k₁ : ℝ) localChart) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, hCSeven⟩ :=
    hGInput 𝒞 g e d (max (max (𝒞.k₁ : ℝ) localChart) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, hCEight⟩ := hGAux 𝒞 g e d (max (max (𝒞.k₁ : ℝ) localChart) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, hTwoCTwo, hCFiveLe, hCAuxLe, hHeightConstLe, hCFinalLe⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht hBoundT
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) localChart) 0 with hK
  have hN : normalizedLogHeight3 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at hBoundT
  have hHeightRatioNonneg : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ normalizedLogHeight3 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hHeightTermNonneg : 0 ≤ ((e : ℝ) + ε) * normalizedLogHeight3 t := mul_nonneg (by positivity) hHeightRatioNonneg
  have hDiscTermNonneg : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at hBoundT
    linarith
  have hLogDisc : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (normalizedLogHeight3 t + 1) := by
    have hDiscBound := hChartBound L L' t y hrel
    rw [mul_div_assoc, ← hN] at hDiscBound
    have h₁ := mul_le_mul_of_nonneg_left hDiscBound hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * normalizedLogHeight3 t + localChart) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : localChart ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk hHeightRatioNonneg]
  have hGood : 𝒞.isAdmissibleChartPoint d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, hLogDisc⟩
  obtain ⟨D, hDSpec, hDBound2, hDBoundAux, hNondeg, hDNonneg, hDConditions, hDFinal⟩ := hC₁ L L' t y hGood
  obtain ⟨denomA2, hIntCoeffs, hCoeffBound, hCoeffFinal⟩ := hC₂ L L' t y D hGood hDSpec hDBound2 hDBoundAux hNondeg hDNonneg hDConditions hDFinal
  have hn : 0 < denomA2 (den true) := hIntCoeffs.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, hSBound, hSFinal2⟩ := hCThree L L' t y D (denomA2 (den true)) hGood hDSpec
    (scaled_chart_bound_mono m₁₂ hDBound2) (le_mul_of_le_coeff hJ₁ m₁₂ hDBoundAux)
    (le_mul_of_le_coeff hJ₁ m₁₂ hNondeg) (fun v => le_mul_of_le_coeff hJ₁ m₁₂ (hDNonneg v))
    (le_mul_of_le_coeff hJ₁ m₁₂ hDConditions) hn (le_mul_of_le_coeff hJ₁ (le_max_right _ _) hCoeffBound)
  have hCOneLe : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨replicatedSquareIndex, hSApply, hSSpec, hS₁, hS₂, hApplied, hCardExceptional, hSAux, hSFinal⟩ := hCFour L L' t y D (denomA2 (den true)) S hGood
    hDSpec (scaled_chart_bound_mono hCOneLe hDBound2) (fun v => le_mul_of_le_coeff hJ₁ hCOneLe (hDNonneg v)) hSp hSBound
    (le_mul_of_le_coeff hJ₁ (le_max_right _ _) hSFinal2)
  obtain ⟨denomB2, hApproxValid, hApproxSpec, hApproxBound, hApproxFinal⟩ := hCFive L L' t y replicatedSquareIndex S hSp hGood hSApply hSSpec hS₁ hS₂ hCardExceptional hSAux hSFinal
  have hnS : 0 < denomB2 (den false) := hApproxValid.1
  obtain ⟨numer2, hPairSpec, hPairBound⟩ := hCSix L L' t y D replicatedSquareIndex hGood hDSpec hSApply
    (le_mul_of_le_coeff hJ₁ (le_max_left _ _) hDBoundAux) (le_mul_of_le_coeff hJ₁ (le_max_right _ _) hS₁)
    (le_mul_of_le_coeff hJ₁ (le_max_left _ _) hNondeg) (le_mul_of_le_coeff hJ₁ (le_max_right _ _) hApplied)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCFiveLe2 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hPairEq, hPairBound2⟩ := hCSeven a a' L L' t y D replicatedSquareIndex (denomA2 (den true)) (denomB2 (den false)) hGood hDSpec hSApply
    (le_mul_of_le_coeff hJ₁ m₁ hNondeg) (le_mul_of_le_coeff hJ₁ m₄ hS₂)
    (le_mul_of_le_coeff hJ₁ m₁ hDConditions) (le_mul_of_le_coeff hJ₁ m₄ hSAux)
    (le_mul_of_le_coeff hJ₁ m₄ hApplied) hn hnS (le_mul_of_le_coeff hJ₁ m₂ hCoeffBound)
    (le_mul_of_le_coeff hJ₁ hCFiveLe2 hApproxBound)
  obtain ⟨coeffs18, hDegreeSpec⟩ := hCardPlLeT 𝒞 (finrank ℚ L) (finrank ℚ L')
    (chartNormRatio D replicatedSquareIndex (denomA2 (den true)) (denomB2 (den false)) g e a a') S hPairEq hSp
  let ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := assembleChartCoeffs denomA2 denomB2 numer2 coeffs18
  obtain ⟨charPowWitness, hCharPowSpec⟩ := hDegreeSpec ζ fun _ => rfl
  have hDPresented : D.EncodesScaledChart _ _ true t y ζ := hIntCoeffs
  have hSquarePresented : replicatedSquareIndex.EncodesScaledChart _ _ false t y ζ := hApproxValid
  have hChartTransition : encodesChartTransition _ _ D replicatedSquareIndex ζ := hPairSpec
  have hRatioBezout : encodesRatioBezoutData _ _ (chartNormRatio D replicatedSquareIndex (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    charPowWitness
  obtain ⟨hNonzero, hunit⟩ := hComponentsUnit 𝒞 g e d a a' K a₀ α L L' t y D replicatedSquareIndex S ζ hGood hDSpec hSApply hDPresented hSquarePresented hChartTransition hRatioBezout
  have hu : ζ (stageFactor 2) = (primeSetPart S (chartNormRatio D replicatedSquareIndex (denomA2 (den true)) (denomB2 (den false))
      g e a a').num : ℤ) := by
    rw [charPowWitness.2.2.2.1, stage_factor_zero_eq_num charPowWitness]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have hNormEst := hCEight a a' ha₀ L L' t y D replicatedSquareIndex (denomA2 (den true)) (denomB2 (den false)) S hGood hDSpec hDBound2 hSp hSBound
    hn hSApply hSSpec hnS hApproxSpec
  have hLogCoeff : ArithmeticCore.integerLogHeight (denomA2 (den true)) = Real.log (denomA2 (den true)) := integer_log_height_eq_log_of_pos2 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hMaxLeAbs : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, hNonzero, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast prime_set_part_pos hSp _
  · intro l
    change ArithmeticCore.integerLogHeight (ζ l) ≤ C * (normalizedLogHeight3 t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact le_mul_of_le_coeff hJ₁ hCFiveLe (hApproxFinal _ rfl)
      · have h₁ := integer_log_height_le_of_abs_le_mul_exp hn (hCoeffFinal (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right hTwoCTwo hJ₁
        change ArithmeticCore.integerLogHeight (denomA2 _) ≤ C * (normalizedLogHeight3 t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) hHeightRatioNonneg]
    · exact le_mul_of_le_coeff hJ₁ hCAuxLe (hPairBound l)
    · have h₁ := hCharPowSpec i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right hHeightConstLe hJ₁
      change ArithmeticCore.integerLogHeight (coeffs18 i) ≤ C * (normalizedLogHeight3 t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [InComponent])
      · have h₁ := integer_log_height_le_of_abs_le_mul_exp hn (hCoeffFinal (Sum.inl (true, l)) rfl)
        change ArithmeticCore.integerLogHeight (denomA2 _) ≤ ArithmeticCore.integerLogHeight (denomA2 (den true)) + C
        rw [hLogCoeff]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [InComponent])
  · change (a' : ℝ) * ArithmeticCore.integerLogHeight (denomA2 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (stageFactor 2) : ℤ) : ℝ)
    rw [hu, hLogCoeff, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') -
      e * normalizedLogHeight3 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * normalizedLogHeight3 t + C < Q := by rw [hQ]; linarith
    have hOneLeDegMul : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hHeightRatioNonneg
    have h₄ := mul_le_mul_of_nonneg_right hOneLeDegMul hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end ArithmeticCore.AbelianHeights2
