/- Reading edition
Produces a constant c such that, under growth and prime size constraints, a cutoff
function yields profiles bounded by three with a prescribed bump shape whose single-layer
versions satisfy the property.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.N.NormalizedAsymmetricTentWeight
public import P.AuxiliaryBounds.C.CutOutEnergyIdentity
public import P.AuxiliaryBounds.D.DigitFiltrationSplittingAtPrimes
public import P.AuxiliaryBounds.S.ScaledCutProfileIdentity
public import P.AuxiliaryBounds.S.SixShiftResidueCoupling
public import P.AuxiliaryBounds.S.SingleLayerAuxiliaryElimination
public import P.AuxiliaryBounds.I.IntegerShearedPairEstimate
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality

set_option maxHeartbeats 800000 in
theorem Setup2.exists_bounded_single_layer_profiles (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal) ∧
      w.Has2 ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := Setup2.exists_exponent_for_pair_of_shifts c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL hSL hPL hLc hLogLeS hSl hGScale hScaleLower hScaleUpper2 hη hEtaAux hEtaL hl hP hPrimePowLeQ hMeasSet hStepLe hStepAux h
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hlPos : (0 : ℝ) < l := by linarith
  have hSNonempty : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.weightSum3
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, hPrimeMax⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) hSNonempty
  set scaleCeil : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with hSecondDenomLower
  have hScaleLeCeil : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ scaleCeil := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast hPrimeMax P hP'
    have hSPowBound2 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ hSPowBound2
      linarith
    exact h2.trans (Nat.le_ceil _)
  have hScaleCeilPos : 0 < scaleCeil := by
    have := hScaleLeCeil P₀ hP₀
    have hSevenLeMaxPrime : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < scaleCeil := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero scaleCeil := ⟨hScaleCeilPos.ne'⟩
  have hCeilMulPowLeQ : (scaleCeil : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (scaleCeil : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := hPrimePowLeQ P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have hOneLeSPowForty : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have hSPowBound2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (scaleCeil : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have hSPowSixtyLower : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hPowLePrimeMulPow : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, hX, -⟩ := exists_nondegenerate_indep (ZMod q₁) (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := exists_nondegenerate_indep (ZMod scaleCeil) hX.1
  have hXY : Uniform2 (pair2 X Y) := nondegenerate_pair_iff.2 ⟨hX, hY, hYX.symm⟩
  have hExistsGammaPair : ∀ P ∈ ω.S, ∃ weight10 γ₂ : ℝ → ℝ≥0, Measurable weight10 ∧ Measurable γ₂ ∧ (∀ μ, (weight10 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight10 μ - PrimeCoordinates.doubleLowerThreshold η l = PrimeCoordinates.energy η l μ) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.residueDigitFiltration P weight10 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.residueDigitFiltration P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.exists_digit_filtration_split (hP P hP').1 (w.uniform_zilber_pink_of_reduction.1 P) hη hEtaAux hl (hP P hP').2 hMeasSet hStepLe hStepAux
  choose! weight10 γ₂ hγ using hExistsGammaPair
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => cut2 (P : ℕ) (weight10 P) μ / l.toNNReal) else 0
    with hF4
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => cut2 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with hgDef
  have hTransformMeasurable : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (cut2 (P : ℕ) γ) := by
    intro P γ hGammaMeasurable2
    unfold cut2
    rw [w.uniform_zilber_pink_of_reduction.1 P]
    exact hGammaMeasurable2.indicator measurableSet_Ioo
  have hTransformBound : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((cut2 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ hGammaBounded μ
    have hc : (cut2 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold cut2
      by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hGammaBounded μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ hlPos.le, div_le_iff₀ hlPos]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hF4, hP', if_true]
      exact ((hTransformMeasurable P _ (hγ P hP').1).div_const _)
    · simp only [hF4, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hgDef, hP', if_true]
      exact ((hTransformMeasurable P _ (hγ P hP').2.1).div_const _)
    · simp only [hgDef, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hF4, hP', if_true]
      exact hTransformBound P _ (hγ P hP').2.2.1 μ
    · simp only [hF4, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hgDef, hP', if_true]
      exact hTransformBound P _ (hγ P hP').2.2.2.1 μ
    · simp only [hgDef, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [hF4, hP', if_true]
    exact cut_out_div_sub_eq_energy_profile (w.uniform_zilber_pink_of_reduction.1 P) hη hEtaAux hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have hTransformProperties : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      isAdmissibleWeight (P : ℕ) γ ∧ isAdmissibleWeight (P : ℕ) (cut2 (P : ℕ) γ) := by
    intro P γ hGammaMeasurable2 hGammaBounded
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hGammaBounded μ)
    have hcb : ∀ μ, cut2 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold cut2
      by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨hGammaMeasurable2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨hTransformMeasurable P γ hGammaMeasurable2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : SampleDomain → ZMod (P : ℕ)) (c : ℕ), Uniform2 (pair2 e₁ e₂) →
      Uniform2 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = AuxiliaryTheory.PrimeCoordinates.scaledCombination e₁ e₂ (c : ℤ) := by
      funext ω
      simp [AuxiliaryTheory.PrimeCoordinates.scaledCombination]
    rw [h2]
    exact Branch2.nondegenerate_line_point_pair he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.digitCone P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨hGammaOneMeas, hGammaTwoMeas, hGammaOneBound, h2b, -, hReduction⟩ := hγ P hP'
    obtain ⟨pOne, hFirstTransformAux⟩ := hTransformProperties P _ hGammaOneMeas hGammaOneBound
    obtain ⟨p2, hSecondTransformAux⟩ := hTransformProperties P _ hGammaTwoMeas h2b
    have hNondegenerateSix : Uniform2 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have hNondegenerateTwo : Uniform2 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hF4, hgDef, hP', if_true]
    rw [smul_box, w.rescale_cut_eq (hP P hP').1 (w.uniform_zilber_pink_of_reduction.1 P) hlPos pOne hFirstTransformAux hNondegenerateSix,
      w.rescale_cut_eq (hP P hP').1 (w.uniform_zilber_pink_of_reduction.1 P) hlPos p2 hSecondTransformAux hNondegenerateTwo]
    exact hReduction e₁ e₂ he
  have hLPowLeS : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have hSmallerExponentResult := hc₂ w ω S G L l η q₁ scaleCeil U X Y f g hreg hL hSL hPL hLPowLeS hLogLeS hSl hGScale hScaleLower hScaleUpper2 hη hEtaAux hl hP hPrimePowLeQ
    hScaleLeCeil hCeilMulPowLeQ hXY hMeasSet hStepLe hfg h
  have hLLeS : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLLeS
  have hSizeParamsQOne : SizeParams ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hScaleUpper2, fun P hP' => ?_⟩
    have := hPrimePowLeQ P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hSPowBound2 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', hXYIndep⟩ := nondegenerate_pair_iff.1 hXY
  have hDataZ : Uniform2 (shift2 X fun ω => 6 * lift2 Y ω) := by
    have h1 := (Indep.shearMatrix hX' hXYIndep fun y : ZMod scaleCeil => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        shift2 X fun ω => 6 * lift2 Y ω := by
      funext ω
      simp [shift2, lift2]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (lift2 (shift2 X fun ω => 2 * lift2 Y ω)) :=
    hXY.1.of_determined fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e
      simp [shift2, lift2, e.1, e.2]
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hBase : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => isDecreasingProfile_singleLayer (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using hLogPLeS P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((singleLayerProfile (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [singleLayerProfile, hm0, if_true]
        linarith [hb P μ]
      · simp only [singleLayerProfile, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have hBaseF : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) := hBase f hfm hfb
  have hBaseG : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (g P)) := hBase g hgm hgb
  have hst : HasUniformProfileBounds ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using hLogPLeS P hP'⟩
    · cases α with
      | inl a => exact (hBaseF.1 P hP').1 a
      | inr a => exact (hBaseG.1 P hP').1 a
    · cases α with
      | inl a => exact (hBaseF.1 P hP').2 a m μ
      | inr a => exact (hBaseG.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      Bounds5 (tau2 S) (Sum.elim E E')
        (Sum.elim (fun _ => lift2 (shift2 X fun ω => 6 * lift2 Y ω)) (fun _ => lift2 (shift2 X fun ω => 2 * lift2 Y ω))) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (_ : Unit) => lift2 (shift2 X fun ω => 6 * lift2 Y ω) o) (fun o α => E α o)) := by
    intro P hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := hPrimePowLeQ P hP'
      have hSPowSixtyLower : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have hPrimePowOneLeCeil : (P : ℕ) ^ 1 ≤ scaleCeil := by
      have h := hScaleLeCeil P hP'
      have hSPowBound2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ scaleCeil := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ scaleCeil)
    obtain ⟨E₆, E'', hu, hi, hESixSpec, he''⟩ := exists_indep_six_shift_residues hXY ((P : ℕ) ^ 1) hm₁ hPrimePowOneLeCeil
    obtain ⟨hESixNondeg, hu'', -⟩ := nondegenerate_pair_iff.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with huEq
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have hIndepAux := Indep.shearMatrix hu'' hi e
    set E₂ : SampleDomain → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with hESecond
    have hETwoNondeg : Uniform2 E₂ := hIndepAux.1
    have hETwoIndep : Indep E₂ (pair2 (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) E₆) := hIndepAux.2
    have hi₂ : Indep E₆ E₂ := (hETwoIndep.mono (factors_through_self _) (snd_factors_through_pair _ _)).symm
    have hp : Uniform2 (pair2 E₆ E₂) := nondegenerate_pair_iff.2 ⟨hESixNondeg, hETwoNondeg, hi₂⟩
    let pairEquiv : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have hSumNondeg : Uniform2 (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := nondegenerate_comp_equiv hp pairEquiv
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have hQRealPos : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hScaleCeilRealPos : (0 : ℝ) < scaleCeil := by exact_mod_cast hScaleCeilPos
    have hSPowTwentyPos : (0 : ℝ) < S ^ 20 := by positivity
    have ht : tau2 S = (S ^ 20)⁻¹ := by unfold tau2; rw [inv_pow]
    have hPrimePowOneCast : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [hPrimePowOneCast, div_le_iff₀ hQRealPos]
      have h := hPrimePowLeQ P hP'
      have hOneLeSPowForty : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have hInvPowPrimeProduct : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have hPrimeLePrimeMulPow : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) hOneLeSPowForty
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / scaleCeil ≤ (S ^ 20)⁻¹ / 4 := by
      rw [hPrimePowOneCast, div_le_iff₀ hScaleCeilRealPos]
      have h := hScaleLeCeil P hP'
      have hScaleCancel : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (scaleCeil : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ hQRealPos]
      have hInvPowCeilProduct : (S ^ 20)⁻¹ / 2 * ((scaleCeil : ℝ) * S ^ 40) = (scaleCeil : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left hCeilMulPowLeQ (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have hTwentyFourLeSPow : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have hESixError : prob (fun o => E₆ o ≠ project2 ((P : ℕ) ^ 1) (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) o) ≤ tau2 S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have hETwoError : prob (fun o => E₂ o ≠ project2 ((P : ℕ) ^ 1) (lift2 (shift2 X fun ω => 2 * lift2 Y ω)) o) ≤ tau2 S := by
      have hShiftTwo := shift_residue_error_le_of_le_six (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have huEqDiff : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [huEq, ZMod.coe_unitOfCoprime]
      have hETwoEq : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [hESecond, huEqDiff]
      have hShiftTwoCast : (shift2 X fun ω => 2 * lift2 Y ω) = shift2 X fun ω => ((2 : ℕ) : ℤ) * lift2 Y ω := by
        simp
      rw [hETwoEq, hShiftTwoCast]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨hSumNondeg, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact hESixError
      | inr _ => exact hETwoError
    · refine hETwoIndep.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [pair2, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have hGNonneg : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have hOneLeLPow : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left hLPowLeS hlPos.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hSl
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 hlPos.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hRegularityResult := Setup2.has_single_layer_of_joint_estimate hreg hSizeParamsQOne hDataZ hV₂ hBaseF hst hind hB he hSmallerExponentResult
  refine hRegularityResult.mono' ?_ ?_
  · have hSPowThirtyLeL : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans hSPowThirtyLeL (le_mul_of_one_le_right hlPos.le hOneLeLPow)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end ZeroEstimates
