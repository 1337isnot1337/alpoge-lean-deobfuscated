/- Reading edition
Assembles lifting and conjugation hypotheses on a generator of a Galois number field to
obtain, for primes in the support, a norm estimate for cone points built from scaled
profile families.
-/

module

public import P.Zeta.I.IntegralCoordinateToleranceAndEntry
public import P.Zeta.S.SaturatedLiftOverBaseField
public import P.Zeta.B.BaseUniformConeApproximation
public import P.Zeta.U.UniformBoundsForProfileFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.SliceAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem eventual_base_mem (w₀ : Setup2 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (hAvoidSmall : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : Setup2 L) (hw : w.toLocalExpansionData = w₀.toLocalExpansionData) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hCZeroLeOne2 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (saturated_of_lift_base w₀ hgen hconj hAvoidSmall)) (Classical.choose (exists_uniform_primitive_element_bound w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hAdmissible22 : UnitIntervalModel ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (exists_uniform_primitive_element_bound w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (hMLarge : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hEventually17 : PrimePowersSmallRelativeToModulus ω S n q₁)
    (hConstantCase2 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (hGLarge2 : B₁ + S ^ 31 + Classical.choose (saturated_of_lift_base w₀ hgen hconj hAvoidSmall) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (hLocal33 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)),
      Uniform2 (fun o i => E i o) → norm2 (binomialConePoint w P n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.toBase5.Has2 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    HasUniformApprox w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • tiltedProfileWeights (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (saturated_of_lift_base w₀ hgen hconj hAvoidSmall) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have hHundredLeS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hSPos : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hQ1Pos : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have hQ1LeMul : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have hQ1mLe : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have hFourLePow : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have hRange : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.SizeParams ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have hQPos : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le hQ1Pos hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log hQPos (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hConstantCase2
    · have hPPowBound : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 hPPowBound
        _ ≤ q₁ := hEventually17 P hP'
        _ ≤ q := by exact_mod_cast hlo
  have hBoundQ1m : PrimePowersSmallRelativeToModulus ω S n (q₁ * m) := fun P hP' => le_trans (hEventually17 P hP') (by exact_mod_cast hQ1LeMul)
  have hLogPBound : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have hPPos : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hPPowBound : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := hEventually17 P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans hQ1LeMul hQ1mLe
      have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have hNLogLe : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hPPowBound
    have hLogNonneg : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans hNLogLe (le_trans (le_mul_of_one_le_left hLogNonneg hD1) hConstantCase2)
  have hRLtP : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have hC0Pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hC0LeOne : (c₀ : ℝ) ≤ 1 := by exact_mod_cast hCZeroLeOne2
  have hOneLeH : 1 ≤ h := hAdmissible22.2.2.2.2.2.2.1
  have hcAux := Classical.choose_spec (saturated_of_lift_base w₀ hgen hconj hAvoidSmall)
  have hSpec := Classical.choose_spec (exists_uniform_primitive_element_bound w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (saturated_of_lift_base w₀ hgen hconj hAvoidSmall) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have hOneLePow11 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have hOneLeRatio : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ hC0Pos]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg hOneLeRatio
    have hHDivNonneg : 0 ≤ h / c₀ := div_nonneg (by linarith) hC0Pos.le
    exact mul_nonneg hcAux.1.le (add_nonneg (mul_nonneg hHDivNonneg (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have hS40Nonneg : 0 ≤ S ^ 40 := by positivity
  have hS31Nonneg : 0 ≤ S ^ 31 := by positivity
  have hB1LeG : B₁ ≤ G := by linarith
  have hB1AddLe : B₁ + S ^ 31 ≤ G := by linarith
  have hInvPos : 0 < S⁻¹ := inv_pos.mpr hSPos
  have hInvLe : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hHundredLeS
  have hInvPowNonneg : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one hInvPos.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left hInvPowNonneg (by linarith)
  have hSixBound : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have hOneLePow11 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have hThreeDiv : 3 / S = 3 * (1 / S) := by ring
  have hSize7 : ZeroEstimates.SizeParams ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (hRange (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans hQ1LeMul hQ1mLe) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have hApplied := hcAux.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ hCZeroLeOne2 hcard hRLtP
    hAdmissible22 hS hG (q₂ := q₁ * m) hBoundQ1m (hRange (q₁ * m) hQ1LeMul hQ1mLe) (one_le_pow₀ hS1) le_rfl hB1AddLe (by linarith)
    (by linarith) (by positivity) hδ1 hν hLocal33
    (fun v hv1 hv2 => enter hreg f h η hc₀ hCZeroLeOne2 hcard hRLtP (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl hBoundQ1m hMLarge
      (hRange (q₁ * m) hQ1LeMul hQ1mLe) hSize7
      (UniformBoundChecks.profileFamily_uniformBounds w f h η hCZeroLeOne2 hcard hAdmissible22 hLogPBound) hB1LeG (by linarith) hQ v ⟨hv1, hv2⟩) τ
  have hKeyApply := hSpec.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ hCZeroLeOne2 hcard hRLtP
    hAdmissible22 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm hEventually17 (hRange q₁ le_rfl (le_trans hQ1LeMul hQ1mLe))
    (hRange (q₁ * m) hQ1LeMul hQ1mLe) (UniformBoundChecks.tiltedWeights_uniformBounds w.uniform_zilber_pink_of_reduction f h η hCZeroLeOne2 hcard hAdmissible22 hLogPBound) hSixBound hGLarge2 (by positivity)
    (by linarith) hδ2 τ hApplied
  have hSumEq : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← hSumEq]
  exact hKeyApply

end ZetaTheory.GridApproximation.SliceAssembly
