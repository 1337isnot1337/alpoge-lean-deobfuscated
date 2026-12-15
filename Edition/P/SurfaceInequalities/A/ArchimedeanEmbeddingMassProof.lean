/- Reading edition
Combines pointwise archimedean bounds near branch points with a planar integral estimate
and a fibre cardinality bound to show rational multiples of sections have embedding mass
at most one.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace archimedean_mass_step_holds

theorem fiber_card_le_degree {K : Type} [Field K] [Algebra Qbar K] (σ : Qbar →+* ℂ) (x : K)
    [FiniteDimensional Qbar⟮x⟯ K] (T : ℂ) :
    ENat.card {χ : SmoothCurveData.embeddingsOver K σ // χ.1 x = T} ≤ finrank Qbar⟮x⟯ K := by
  rcases isEmpty_or_nonempty {χ : SmoothCurveData.embeddingsOver K σ // χ.1 x = T} with h | h
  · rw [(ENat.card_eq_zero_iff_empty _).mpr h]; exact zero_le
  obtain ⟨χ₀⟩ := h
  let L := Qbar⟮x⟯
  let τ : L →+* ℂ := χ₀.1.1.comp (algebraMap L K)
  letI : Algebra L ℂ := τ.toAlgebra
  letI : Algebra Qbar ℂ := σ.toAlgebra
  have key : ∀ χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 x = T}, ∀ l : L,
      χ.1.1 (algebraMap L K l) = τ l := by
    intro χ l
    let f : ∀ _ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 x = T}, L →ₐ[Qbar] ℂ := fun χ =>
      { toRingHom := χ.1.1.comp (algebraMap L K)
        commutes' := fun a => by
          have := congrArg (fun g => g a) χ.1.2
          simpa [RingHom.algebraMap_toAlgebra] using this }
    have : f χ = f χ₀ := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [f, χ.2, χ₀.2]
    exact congrArg (fun g => g l) this
  let F : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 x = T} → (K →ₐ[L] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun l => key χ l }
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg AlgHom.toRingHom h
  calc ENat.card _ ≤ ENat.card (K →ₐ[L] ℂ) := ENat.card_le_card_of_injective hF
    _ = Nat.card (K →ₐ[L] ℂ) := by simp
    _ ≤ _ := by exact_mod_cast card_algHom_le_finrank L K ℂ

theorem point2 {a ρ r R B c e d : ℝ} {w : ℕ} (hw : 0 < w) (ha : 0 ≤ a) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 < R) (hB : 0 ≤ B) (hc : 0 ≤ c) (hDetNe51 : 0 ≤ d) (hd : d ≤ e * (2 / w))
    (h : a * ρ ^ w ≤ B * min 1 (min (ρ / r) (R / ρ)) ^ e) :
    (c * a) ^ (2 / w : ℝ) ≤ (c * B) ^ (2 / w : ℝ) * (min (ρ / r) (R / ρ) ^ d / ρ ^ 2) := by
  set m := min 1 (min (ρ / r) (R / ρ)) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min (div_pos hρ hr) (div_pos hR hρ))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmm : m ≤ min (ρ / r) (R / ρ) := min_le_right _ _
  have hRhoPowPos : 0 < ρ ^ w := pow_pos hρ w
  have h1 : c * a ≤ c * B * m ^ e / ρ ^ w := by
    rw [le_div_iff₀ hRhoPowPos]
    calc c * a * ρ ^ w = c * (a * ρ ^ w) := by ring
      _ ≤ c * (B * m ^ e) := mul_le_mul_of_nonneg_left h hc
      _ = c * B * m ^ e := by ring
  have hp : (0 : ℝ) ≤ 2 / w := by positivity
  have hMulDivEq : (w : ℝ) * (2 / w) = ((2 : ℕ) : ℝ) := by
    have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp; norm_num
  calc (c * a) ^ (2 / w : ℝ) ≤ (c * B * m ^ e / ρ ^ w) ^ (2 / w : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 hp
    _ = (c * B) ^ (2 / w : ℝ) * m ^ (e * (2 / w)) / ρ ^ 2 := by
        rw [Real.div_rpow (by positivity) hRhoPowPos.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hm0.le, ← Real.rpow_natCast ρ w, ← Real.rpow_mul hρ.le, hMulDivEq,
          Real.rpow_natCast]
    _ ≤ (c * B) ^ (2 / w : ℝ) * m ^ d / ρ ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hd
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ ≤ (c * B) ^ (2 / w : ℝ) * min (ρ / r) (R / ρ) ^ d / ρ ^ 2 := by
        gcongr
    _ = _ := by ring

end archimedean_mass_step_holds

theorem archimedean_mass_step_holds : ArchimedeanMassStep := by
  intro hV hIP hAux N₀ N w δ hδ
  obtain ⟨A₁, hA₁⟩ := hIP N₀ N w
  by_cases hPos62 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨0, ?_⟩
    intro K _ _ _ X s b hB hdeg hN hw
    exfalso
    apply hPos62
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, hNPos⟩ := hPos62
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hNPosReal : (0 : ℝ) < N₀ := by exact_mod_cast hNPos
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have hDetNe51 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, hA₂⟩ := hAux d hDetNe51
  set A₁' := max A₁ 0 with hPosCaseEq
  set A₂' := max A₂ 0 with hNegCaseEq
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with hBDef
  have hAOneNonneg : 0 ≤ A₁' := le_max_right _ _
  have hATwoNonneg : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), ?_⟩
  intro K _ _ _ X s b hB hdeg hN hw σ r R φ hφ hPhiBound hPhiAux q hq
  have hfin : FiniteDimensional Qbar⟮X.x⟯ K := (hV.exists_order_set_card_eq_finrank Qbar K X s b hB).2.1
  have hTwo := hB.two
  have hrR : r ≤ R := by
    have hOneNeZero : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (hPhiAux.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hOneNeZero).1.trans (hPhiAux.2 _ _ hOneNeZero).2
  have hr : 0 < r := hPhiAux.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set scaleFactor : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with hCBound3
  have hScaleNonneg : 0 ≤ scaleFactor := by positivity
  have hCharBound : ∀ T : ℂ, ∀ χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (scaleFactor * ∑ i, g i T) := by
    intro T χ
    have hNormEq : (fun a => ‖χ.1.1 (algebraMap Qbar K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB hdeg hN hw χ.1.1 r R φ hφ (hNormEq ▸ hPhiBound) (hNormEq ▸ hPhiAux)
    have hρ : ‖χ.1.1 (X.x - algebraMap Qbar K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨hFirstPart, hSecondPart⟩ := hi _ rfl
    rw [hρ] at hFirstPart hSecondPart
    have hNormSmul : ‖χ.1.1 ((q : Qbar) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hNormSmul]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ scaleFactor * g i T := by
          have hbd' := hSecondPart.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact archimedean_mass_step_holds.point2 hw (norm_nonneg _) hFirstPart hr hR hAOneNonneg (abs_nonneg _)
            hDetNe51.le (min_le_right _ _) hbd'
      _ ≤ scaleFactor * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) hScaleNonneg
  have hWeightLe : indexWeight X ≤ N₀ := by omega
  have hSumBound : ∀ T : ℂ, (∑' χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (scaleFactor * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
          ENNReal.ofReal (scaleFactor * ∑ i, g i T) := ENNReal.tsum_le_tsum (hCharBound T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := archimedean_mass_step_holds.fiber_card_le_degree σ X.x T
          have h2 : (finrank Qbar⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast hWeightLe
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (scaleFactor * ∑ i, g i T) =
      ENNReal.ofReal scaleFactor * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul hScaleNonneg, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have hMeas : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have hProdLeOne : (N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have hOneLeRatio : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have hNonneg : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have hRpowLeOne := Real.rpow_le_one hNonneg hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        scaleFactor * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have hRpowLe : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le hOneLeRatio
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * scaleFactor * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = scaleFactor * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ scaleFactor * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [hBDef]
          linarith
      _ ≤ 1 := hsplit ▸ hRpowLeOne
  unfold SmoothCurveData.embeddingMass
  calc ∫⁻ T : ℂ, ∑' χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (scaleFactor * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono hSumBound
    _ = (N₀ : ENNReal) * ENNReal.ofReal scaleFactor * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => hMeas i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal scaleFactor * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * scaleFactor) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hProdLeOne
    _ = 1 := ENNReal.ofReal_one

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
