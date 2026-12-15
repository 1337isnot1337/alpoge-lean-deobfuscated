/- Reading edition
Composes computable intermediate bounds and combines integer chart coefficients,
approximations and rational Bézout data to establish the resulting computable bound.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AtlasAssembly AuxiliaryPointData

private def enlargeBound (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma le_enlarge_bound (F : ℕ → ℕ) (M : ℕ) : M ≤ enlargeBound F M := le_max_left _ _

private lemma apply_le_enlarge_bound (F : ℕ → ℕ) (M : ℕ) : F M ≤ enlargeBound F M := le_max_right _ _

private def combinedChartBound (homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux : ℕ → ℕ) (fSecondary gBound : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := enlargeBound F₁ (enlargeBound homogenized N)
  let M₃ := enlargeBound F₃ (enlargeBound F₂ M₁)
  let M₄ := enlargeBound F₄ M₃
  let M₅ := max M₄ (fSecondary M₄ (c₀ M₃))
  2 * F₂ M₁ + fSecondary M₄ (c₀ M₃) + fAux M₅ + (2 * gAux M₅ * (a + a' + 1) + 1) +
    gBound M₅ (c₀ M₃) * (a + a' + 1)

private lemma combined_chart_bound_computable {homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux : ℕ → ℕ}
    {fSecondary gBound : ℕ → ℕ → ℕ} (hHomogenizedComputable : Computable homogenized) (hFOneComputable : Computable F₁) (hFTwoComputable : Computable F₂)
    (hFThreeComputable : Computable F₃) (hPrime10 : Computable c₀) (hFFourComputable : Computable F₄) (hFAuxComputable : Computable fAux)
    (hGAuxComputable : Computable gAux) (hFBoundComputable : Computable₂ fSecondary) (hGBoundComputable : Computable₂ gBound) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      combinedChartBound homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux fSecondary gBound x.1 x.2.2.1 x.2.2.2) := by
  have hComputableComp3 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have hComputableComp : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have hComputableComp2 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => enlargeBound F (f x) := fun hF hf => hComputableComp2 hf (hF.comp hf)
  have computable_nat_const : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    hComputableComp3 (hComputableComp3 (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_nat_const 1)
  have hM₁ := cS hFOneComputable (cS hHomogenizedComputable hN)
  have hMThreeEq := cS hFThreeComputable (cS hFTwoComputable hM₁)
  have hc := hPrime10.comp hMThreeEq
  have hMDef7 := cS hFFourComputable hMThreeEq
  have h₅ := hFBoundComputable.comp hMDef7 hc
  have hMFive := hComputableComp2 hMDef7 h₅
  exact hComputableComp3 (hComputableComp3 (hComputableComp3 (hComputableComp3 (hComputableComp (computable_nat_const 2) (hFTwoComputable.comp hM₁)) h₅) (hFAuxComputable.comp hMFive))
    (hComputableComp3 (hComputableComp (hComputableComp (computable_nat_const 2) (hGAuxComputable.comp hMFive)) hA) (computable_nat_const 1))) (hComputableComp (hGBoundComputable.comp hMFive hc) hA)

private lemma is_bounded_mono2 {𝒞 : Cone} {N M : ℕ} (h : 𝒞.HasComplexityAtMost N) (hNM : N ≤ M) :
    𝒞.HasComplexityAtMost M := by
  obtain ⟨firstWitness, q, hQSpec, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have hNLeM : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨firstWitness, q, hQSpec, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans hNLeM⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans hNLeM⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans hNLeM⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans hNLeM⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans hNLeM⟩⟩

private lemma k_one_le_of_bounded {𝒞 : Cone} {N : ℕ} (h : 𝒞.HasComplexityAtMost N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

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

private lemma le_mul_of_nat_coeff_le {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma integer_log_height_eq_log_of_pos2 {n : ℤ} (hn : 0 < n) : ArithmeticCore.integerLogHeight n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ArithmeticCore.integerLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma integer_log_height_le_log_add {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : ArithmeticCore.integerLogHeight x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma prime_set_part_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < primeSetPart S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma stage_factor_zero_eq_num {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : AtlasAssembly 𝒞 d₀ d' → ℤ} (h : encodesRatioBezoutData d₀ d' X S ζ) : ζ (stageFactor 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def assembleChartCoeffs {𝒞 : Cone} {d₀ d' : ℕ} (primaryCoeffs approxCoeffs3 auxCoeffs : AtlasAssembly 𝒞 d₀ d' → ℤ)
    (combinedCoeffs : Fin 6 → ℤ) : AtlasAssembly 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => primaryCoeffs (Sum.inl (true, l))
  | Sum.inl (false, l) => approxCoeffs3 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => auxCoeffs (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => combinedCoeffs i

theorem computable_chart_bound_assembly : MarkedPointBoundsFromInputs := by
  rintro ⟨homogenized, hHomogenizedComputable, hCP⟩ ⟨F₁, hFOneComputable, hCOneExists⟩ ⟨F₂, hFTwoComputable, hLeT⟩ ⟨F₃, hFThreeComputable, hPIn⟩ ⟨fIntermediate, F₄, hPrime10, hFFourComputable, hCFourExists⟩
    ⟨fSecondary, hFBoundComputable, hFSecondarySpec⟩ ⟨fAux, hFAuxComputable, hFAuxSpec⟩ hCardPlLeT ⟨gAux, hGAuxComputable, hGInput2⟩ ⟨gBound, hGBoundComputable, stageLemma⟩ hComponentsUnit
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    combined_chart_bound_computable hHomogenizedComputable hFOneComputable hFTwoComputable hFThreeComputable hPrime10 hFFourComputable hFAuxComputable hGAuxComputable hFBoundComputable hGBoundComputable, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg hEPos heN hAParam a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht hNoPair
  subst hL hL'
  obtain ⟨M₀, hMZeroDef⟩ : ∃ M, M = enlargeBound homogenized N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = enlargeBound F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = enlargeBound F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, hMThreeEq⟩ : ∃ M, M = enlargeBound F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = fIntermediate M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, hMDef7⟩ : ∃ M, M = enlargeBound F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, hMFive⟩ : ∃ M, M = max M₄ (fSecondary M₄ c₀) := ⟨_, rfl⟩
  have hBoundEq : combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' =
      2 * F₂ M₁ + fSecondary M₄ c₀ + fAux M₅ + (2 * gAux M₅ * (a + a' + 1) + 1) +
        gBound M₅ c₀ * (a + a' + 1) := by
    subst hMZeroDef hM₁ hM₂ hMThreeEq hc₀ hMDef7 hMFive; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, hCThreeDef⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, hCFourDef⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, hCFiveDef⟩ : ∃ C, C = fSecondary M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, hCSixDef⟩ : ∃ C, C = fAux M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, hCSevenDef⟩ : ∃ C, C = gAux M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, hCEightDef⟩ : ∃ C, C = gBound M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := hMZeroDef ▸ le_enlarge_bound _ _
  have h₀ : homogenized N ≤ M₀ := hMZeroDef ▸ apply_le_enlarge_bound _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ le_enlarge_bound _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ apply_le_enlarge_bound _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ le_enlarge_bound _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ apply_le_enlarge_bound _ _
  have n₃ : M₂ ≤ M₃ := hMThreeEq ▸ le_enlarge_bound _ _
  have k₃ : C₃ ≤ M₃ := hCThreeDef ▸ hMThreeEq ▸ apply_le_enlarge_bound _ _
  have n₄ : M₃ ≤ M₄ := hMDef7 ▸ le_enlarge_bound _ _
  have k₄ : C₄ ≤ M₄ := hCFourDef ▸ hMDef7 ▸ apply_le_enlarge_bound _ _
  have hMFourLeMFive : M₄ ≤ M₅ := hMFive ▸ le_max_left _ _
  have hCFiveLeMFive : C₅ ≤ M₅ := hCFiveDef ▸ hMFive ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (homogenized N) with hK
  have hKLeMZero : K ≤ M₀ := max_le ((k_one_le_of_bounded h𝒞).trans n₀) h₀
  have hN : normalizedLogHeight3 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at hNoPair
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hEpsEq3
  have hε : 0 < ε := by positivity
  have hHeightRatioNonneg : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ normalizedLogHeight3 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' : ℕ) :=
    Nat.cast_nonneg _
  have hHeightTermNonneg : 0 ≤ ((e : ℝ) + ε) * normalizedLogHeight3 t := mul_nonneg (by positivity) hHeightRatioNonneg
  have hDiscTermNonneg : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at hNoPair
    linarith
  have hDiscLe : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (normalizedLogHeight3 t + 1) := by
    have hCPApp := hCP 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at hCPApp
    have h₁ := mul_le_mul_of_nonneg_left hCPApp hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * normalizedLogHeight3 t + homogenized N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (homogenized N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk hHeightRatioNonneg]
  have hConditions : 𝒞.isAdmissibleChartPoint d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, hDiscLe⟩
  have s₀ := is_bounded_mono2 h𝒞 n₀
  have s₁ := is_bounded_mono2 h𝒞 (n₀.trans n₁)
  have s₂ := is_bounded_mono2 h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := is_bounded_mono2 h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := is_bounded_mono2 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := is_bounded_mono2 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans hMFourLeMFive)))))
  obtain ⟨D, hDSpec, hDBound2, hDBoundTwo, hNondeg, hDNonneg, hDConditions, hDFinal⟩ :=
    hCOneExists 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) hKLeMZero L L' t y hConditions
  rw [← hC₁] at hDBound2 hDBoundTwo hNondeg hDNonneg hDConditions hDFinal
  obtain ⟨primaryCoeffs, hStepSpec, hStepBound, hStepFinal⟩ := hLeT 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D hConditions hDSpec hDBound2 hDBoundTwo hNondeg hDNonneg hDConditions hDFinal
  rw [← hC₂] at hStepBound hStepFinal
  have hn : 0 < primaryCoeffs (den true) := hStepSpec.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, hSBound, hSFinal2⟩ := hPIn 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (primaryCoeffs (den true)) hConditions hDSpec (scaled_chart_bound_mono b₁₂ hDBound2)
    (le_mul_of_nat_coeff_le hJ₁ (k₁.trans n₂) hDBoundTwo) (le_mul_of_nat_coeff_le hJ₁ (k₁.trans n₂) hNondeg)
    (fun v => le_mul_of_nat_coeff_le hJ₁ (k₁.trans n₂) (hDNonneg v)) (le_mul_of_nat_coeff_le hJ₁ (k₁.trans n₂) hDConditions)
    hn (le_mul_of_nat_coeff_le hJ₁ k₂ hStepBound)
  rw [← hCThreeDef] at hSFinal2
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, hBoundSpec⟩ := hCFourExists 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨replicatedPresentation, hSApply, hSSpec, hS₁, hS₂, hApplied, hCardExceptional, hSAux, hSFinal⟩ := hBoundSpec L L' t y D (primaryCoeffs (den true)) S
    hConditions hDSpec (scaled_chart_bound_mono b₁₃ hDBound2)
    (fun v => le_mul_of_nat_coeff_le hJ₁ (k₁.trans (n₂.trans n₃)) (hDNonneg v)) hSp hSBound
    (le_mul_of_nat_coeff_le hJ₁ k₃ hSFinal2)
  rw [← hc₀] at hSSpec
  rw [← hCFourDef] at hS₁ hS₂ hApplied hCardExceptional hSAux hSFinal
  obtain ⟨approxCoeffs3, hApproxValid, hApproxSpec, hApproxBound, hApproxFinal⟩ := hFSecondarySpec 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y replicatedPresentation S hSp hConditions hSApply hSSpec (le_mul_of_nat_coeff_le hJ₁ k₄ hS₁)
    (le_mul_of_nat_coeff_le hJ₁ k₄ hS₂) (fun v => le_mul_of_nat_coeff_le hJ₁ k₄ (hCardExceptional v))
    (le_mul_of_nat_coeff_le hJ₁ k₄ hSAux) (fun f => le_mul_of_nat_coeff_le hJ₁ k₄ (hSFinal f))
  rw [← hCFiveDef] at hApproxBound hApproxFinal
  have hnS : 0 < approxCoeffs3 (den false) := hApproxValid.1
  have hC1LeM5 : C₁ ≤ M₅ := by omega
  have hC2LeM5 : C₂ ≤ M₅ := by omega
  have hC4LeM5 : C₄ ≤ M₅ := by omega
  obtain ⟨auxCoeffs, hSpecializes, hApproxCoeffsBound⟩ := hFAuxSpec 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D replicatedPresentation hConditions hDSpec hSApply (le_mul_of_nat_coeff_le hJ₁ hC1LeM5 hDBoundTwo) (le_mul_of_nat_coeff_le hJ₁ hC4LeM5 hS₁)
    (le_mul_of_nat_coeff_le hJ₁ hC1LeM5 hNondeg) (le_mul_of_nat_coeff_le hJ₁ hC4LeM5 hApplied)
  rw [← hCSixDef] at hApproxCoeffsBound
  obtain ⟨gWitness, hGSpec⟩ := hGInput2 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D replicatedPresentation (primaryCoeffs (den true)) (approxCoeffs3 (den false)) hConditions hDSpec hSApply
    (le_mul_of_nat_coeff_le hJ₁ hC1LeM5 hNondeg) (le_mul_of_nat_coeff_le hJ₁ hC4LeM5 hS₂)
    (le_mul_of_nat_coeff_le hJ₁ hC1LeM5 hDConditions) (le_mul_of_nat_coeff_le hJ₁ hC4LeM5 hSAux)
    (le_mul_of_nat_coeff_le hJ₁ hC4LeM5 hApplied) hn hnS (le_mul_of_nat_coeff_le hJ₁ hC2LeM5 hStepBound)
    (le_mul_of_nat_coeff_le hJ₁ hCFiveLeMFive hApproxBound)
  rw [← hCSevenDef] at hGSpec
  obtain ⟨combinedCoeffs, hDegreeSpec⟩ := hCardPlLeT 𝒞 (finrank ℚ L) (finrank ℚ L')
    (chartNormRatio D replicatedPresentation (primaryCoeffs (den true)) (approxCoeffs3 (den false)) g e a a') S gWitness hSp
  let ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := assembleChartCoeffs primaryCoeffs approxCoeffs3 auxCoeffs combinedCoeffs
  obtain ⟨charPowWitness, hCharPowSpec⟩ := hDegreeSpec ζ fun _ => rfl
  have hDPresented : D.EncodesScaledChart _ _ true t y ζ := hStepSpec
  have hSquarePresented : replicatedPresentation.EncodesScaledChart _ _ false t y ζ := hApproxValid
  have hChartTransition : encodesChartTransition _ _ D replicatedPresentation ζ := hSpecializes
  have hRatioBezout : encodesRatioBezoutData _ _ (chartNormRatio D replicatedPresentation (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    charPowWitness
  obtain ⟨unitElem, hunit⟩ := hComponentsUnit 𝒞 g e d a a' K a₀ α L L' t y D replicatedPresentation S ζ hConditions hDSpec hSApply hDPresented hSquarePresented hChartTransition
    hRatioBezout
  have hu : ζ (stageFactor 2) = (primeSetPart S (chartNormRatio D replicatedPresentation (primaryCoeffs (den true)) (approxCoeffs3 (den false))
      g e a a').num : ℤ) := by
    rw [charPowWitness.2.2.2.1, stage_factor_zero_eq_num charPowWitness]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [hEpsEq3, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have hGBound := stageLemma 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D replicatedPresentation (primaryCoeffs (den true)) (approxCoeffs3 (den false)) S hConditions hDSpec
    (scaled_chart_bound_mono (by exact_mod_cast hC1LeM5) hDBound2) hSp hSBound hn hSApply hSSpec hnS hApproxSpec
  rw [← hCEightDef] at hGBound
  have hLogCoeff : ArithmeticCore.integerLogHeight (primaryCoeffs (den true)) = Real.log (primaryCoeffs (den true)) := integer_log_height_eq_log_of_pos2 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have hCastEq : ((combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [hBoundEq, ← hC₂, ← hCFiveDef, ← hCSixDef, ← hCSevenDef, ← hCEightDef]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have hC5Nonneg : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have hC7Nonneg : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have hC8Nonneg : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have hC7MulNonneg : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg hC7Nonneg hsum
  have hC8MulNonneg : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg hC8Nonneg hsum
  refine ⟨ζ, unitElem, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast prime_set_part_pos hSp _
  · intro l
    change ArithmeticCore.integerLogHeight (ζ l) ≤ ((combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' : ℕ) : ℝ) *
      (normalizedLogHeight3 t + 1)
    rw [hCastEq]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : ArithmeticCore.integerLogHeight (approxCoeffs3 (Sum.inl (false, l))) ≤ C₅ * (normalizedLogHeight3 t + 1) :=
          hApproxFinal (Sum.inl (false, l)) rfl
        change ArithmeticCore.integerLogHeight (approxCoeffs3 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := integer_log_height_le_log_add hn (Nat.cast_nonneg _) (hStepFinal (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (normalizedLogHeight3 t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : ArithmeticCore.integerLogHeight (primaryCoeffs (Sum.inl (true, l))) ≤ (2 * C₂) * (normalizedLogHeight3 t + 1) := by
          linarith
        change ArithmeticCore.integerLogHeight (primaryCoeffs _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := hApproxCoeffsBound l
      change ArithmeticCore.integerLogHeight (auxCoeffs _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := hCharPowSpec i
      have h₂ : ArithmeticCore.integerLogHeight (combinedCoeffs i) ≤ (2 * C₇ * s + 1) * (normalizedLogHeight3 t + 1) := by
        calc ArithmeticCore.integerLogHeight (combinedCoeffs i) ≤ 2 * (C₇ * s * (normalizedLogHeight3 t + 1)) + 1 * (normalizedLogHeight3 t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (normalizedLogHeight3 t + 1) := by ring
      change ArithmeticCore.integerLogHeight (combinedCoeffs i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change ArithmeticCore.integerLogHeight (ζ l) ≤ ArithmeticCore.integerLogHeight (ζ (den true)) +
      ((combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' : ℕ) : ℝ)
    rw [hCastEq]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [InComponent])
      · have h₁ := integer_log_height_le_log_add hn (Nat.cast_nonneg _) (hStepFinal (Sum.inl (true, l)) rfl)
        change ArithmeticCore.integerLogHeight (primaryCoeffs _) ≤ ArithmeticCore.integerLogHeight (primaryCoeffs (den true)) + _
        rw [hLogCoeff]
        linarith
    · exact absurd hl (by simp [InComponent])
  · change (a' : ℝ) * ArithmeticCore.integerLogHeight (primaryCoeffs (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (stageFactor 2) : ℤ) : ℝ)
    rw [hu, hLogCoeff, ← hN, Int.cast_natCast]
    have hEpsRewrite : (a : ℝ) * normalizedLogHeight3 t / (2 * ((n : ℝ) + 1)) = ε * a * normalizedLogHeight3 t / 2 := by
      rw [hEpsEq3]
      field_simp
    rw [hEpsRewrite]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') -
      e * normalizedLogHeight3 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * normalizedLogHeight3 t + ((combinedChartBound homogenized F₁ F₂ F₃ fIntermediate F₄ fAux gAux fSecondary gBound N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [hCastEq] at hQ₁
    have hOneLeDegMul : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hHeightRatioNonneg
    have hSumNonneg : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, hC5Nonneg, c₆, hC7MulNonneg, hC8MulNonneg]
    have h₄ := mul_le_mul_of_nonneg_right hOneLeDegMul hSumNonneg
    linarith only [hGBound, h₁, h₃, h₄, c₂, hC5Nonneg, c₆, hC7MulNonneg, hC8MulNonneg]

end ArithmeticCore.AbelianHeights2
