/- Reading edition
Builds finiteness instances and conjugate character coefficients on cyclic subgroups,
inverts class functions, and assembles logarithmic derivatives to show a decomposition of
Frobenius densities exists.
-/

module

public import P.Zeta.I.InducedEulerContinuation
public import P.Zeta.C.CompletedInducedFunction
public import P.Zeta.C.CompletedInducedZerosOnLine
public import P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
public import P.Zeta.F.FrobeniusShareSeriesBounds
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.LogDerivDecompositionBuild

open NumberField Complex

theorem norm_character_eq_one3 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem finite_complex_unit_characters (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def fintypeSubgroup (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def fintypeCharacters (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := finite_complex_unit_characters H
  Fintype.ofFinite _

attribute [local instance] fintypeSubgroup fintypeCharacters

section LFunctions

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def conjCharCoeff (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem conjCharCoeff_inv (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    conjCharCoeff σ⁻¹ k = starRingEnd ℂ (conjCharCoeff σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [conjCharCoeff]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (norm_character_eq_one3 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [conjCharCoeff]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem sum_conjCharCoeff_eq (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, conjCharCoeff σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [conjCharCoeff]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [conjCharCoeff]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_conj_trivialIndicator (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (trivialIndicator ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [trivialIndicator]
  · intro ψ _ h
    simp [trivialIndicator, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LFunctions

theorem character_inversion_class_function {G : Type} [Group G] [Fintype G] (hAux37 : cyclicInducedOrthogonality) (hMI : inducedCharacterAverage)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * inducedCharacter (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * inducedCharacter (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := hAux37 G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          inducedCharacter (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          inducedCharacter (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem trivialIndicator_zero_or_one {H : Type*} [Group H] (ψ : H →* ℂˣ) : trivialIndicator ψ = 0 ∨ trivialIndicator ψ = 1 := by
  unfold trivialIndicator
  split_ifs <;> simp

theorem log_deriv_euler_product {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (hENe2 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem exists_conj_involution (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end ZetaTheory.AuxiliaryInterpolation.LogDerivDecompositionBuild

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField Complex LogDerivDecompositionBuild

attribute [local instance] LogDerivDecompositionBuild.fintypeSubgroup LogDerivDecompositionBuild.fintypeCharacters

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem nonempty_log_deriv_decomposition (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (hDataZ : dedekindZetaFunctionalEquation)
    (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) (hDescent5 : inducedPowerSum) (hAux37 : cyclicInducedOrthogonality) (hMI : inducedCharacterAverage) :
    Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare M)) := by
  choose F hFDiff2 hFEq coeffA3 exponent21 hFEq10 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    exists_entire_induced_euler hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    LocalFactors.frobenius_series_logDeriv_identity hR k.1 k.2
  choose hEDiff hENe2 hWitness30 hExists7 hEProp3 using hE
  choose growthConst2 hGrowth30 using hWitness30
  choose lowerConst hLowerPos3 hFnBound using hExists7
  choose lowerExp hReBound using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    LocalFactors.artinLogSeries_bounded_right (inducedCharacter k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := exists_conj_involution φ
  have hProductNormLower : ∀ k (t : ℝ), Real.exp (-lowerExp k) * lowerConst k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have hReEqTwo : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, hFEq k _ (by rw [hReEqTwo]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ trivialIndicator k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-lowerExp k) ≤ Real.exp (artinLogSeries (inducedCharacter k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := hReBound k (2 + t * I) (by rw [hReEqTwo])
      have := Complex.abs_re_le_norm (artinLogSeries (inducedCharacter k.1 k.2) (2 + t * I))
      have := neg_abs_le (artinLogSeries (inducedCharacter k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := hFnBound k (2 + t * I) (by rw [hReEqTwo])
    calc Real.exp (-lowerExp k) * lowerConst k
        ≤ (1 * Real.exp (artinLogSeries (inducedCharacter k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (hLowerPos3 k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have hLowerBoundPos : ∀ k, 0 < Real.exp (-lowerExp k) * lowerConst k := fun k => mul_pos (Real.exp_pos _) (hLowerPos3 k)
  obtain ⟨C, hCPos, hCF, hCBound6⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |coeffA3 k| * |growthConst2 k| ≤ C) ∧
      ∀ k, (Real.exp (-lowerExp k) * lowerConst k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (hLowerBoundPos k).le)
    have hSumInvLe : ∀ k, |coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹ ≤
        ∑ k, (|coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|coeffA3 k| * |growthConst2 k| + (Real.exp (-lowerExp k) * lowerConst k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := hSumInvLe k
      have := inv_nonneg.2 (hLowerBoundPos k).le
      linarith
    · have := hSumInvLe k
      have := mul_nonneg (abs_nonneg (coeffA3 k)) (abs_nonneg (growthConst2 k))
      linarith
  obtain ⟨B, hUniformBound⟩ : ∃ B : ℝ, ∀ k, exponent21 k ≤ B :=
    ⟨∑ k, |exponent21 k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |exponent21 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have hLogDerivProduct : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (trivialIndicator k.2 : ℂ) / (s - 1) + deriv (artinLogSeries (inducedCharacter k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => log_deriv_euler_product (trivialIndicator_zero_or_one k.2) hs
      (LocalFactors.hasDerivAt_artinLogSeries (inducedCharacter k.1 k.2) hs).differentiableAt.hasDerivAt
      ((hEDiff k) s) (hENe2 k s (by linarith)) (hFEq k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := conjCharCoeff
    C := C
    B := B
    hDifferentiable := fun k => (hFDiff2 k).mul (hEDiff k)
    hNonvanish := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, hXiSpec, hXiEq2⟩ := exists_completed_induced_function hH hR k.1 k.2 (F k) (hFDiff2 k) (hFEq k) φ τ hτ
      have hXiEstimate := completed_induced_ne_zero_off_line hH hR hDataZ hERHInput hDescent5 k.1 k.2 (F k) (hFDiff2 k) (hFEq k) φ τ hτ a b ha hb Ξ hXiSpec
        hXiEq2 s hs.ne'
      rw [hXiEq2 s (by linarith)] at hXiEstimate
      exact mul_ne_zero (right_ne_zero_of_mul hXiEstimate) (hENe2 k s (by linarith))
    upperBound6 := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := hFEq10 k s (by linarith)
      have hE := hGrowth30 k s hs
      have hp : (1 + ‖s‖) ^ exponent21 k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (hUniformBound k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ exponent21 k := Real.rpow_nonneg (by linarith) _
      have hNormPowNonneg : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|coeffA3 k| * (1 + ‖s‖) ^ B) * |growthConst2 k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) hNormPowNonneg)
            calc ‖F k s‖ ≤ coeffA3 k * (1 + ‖s‖) ^ exponent21 k := hF
              _ ≤ |coeffA3 k| * (1 + ‖s‖) ^ exponent21 k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |coeffA3 k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|coeffA3 k| * |growthConst2 k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) hNormPowNonneg
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (hProductNormLower k t)
      exact (one_div_le hCPos (hLowerBoundPos k)).2 (by rw [one_div]; exact hCBound6 k)
    coefInv := conjCharCoeff_inv
    seriesHasSum := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, conjCharCoeff σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (LocalFactors.CharacterMap.summable_frobeniusPowerTerm σ hs).hasSum using 1
      change _ = frobeniusLogSeries σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (trivialIndicator ψ : ℂ) / (s - 1) -
              ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * frobeniusLogSeries g s := by
        intro ψ
        have h := hEProp3 ⟨_, ψ⟩ s hs
        rw [hLogDerivProduct ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [sum_conjCharCoeff_eq σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((trivialIndicator ψ : ℂ) / (s - 1) -
              ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * frobeniusLogSeries g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (trivialIndicator ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * frobeniusLogSeries g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := character_inversion_class_function hAux37 hMI σ (fun g => frobeniusLogSeries g s)
        (fun x => LocalFactors.frobeniusLogSeries_conj_invariant σ x s)
      beta_reduce at h2
      rw [e1, sum_conj_trivialIndicator, h2]
      field_simp
      ring }⟩

end ZetaTheory.AuxiliaryInterpolation
