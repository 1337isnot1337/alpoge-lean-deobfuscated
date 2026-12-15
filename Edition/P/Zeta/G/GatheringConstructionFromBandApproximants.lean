/- Reading edition
Assembles a gathering structure from finite place data, verifies the weighted combination
property and derives existence under band approximation and scaling assumptions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.R.ReductionMapConstruction
public import P.Zeta.G.GoodPointAssembly

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ZetaTheory.RealizationSystem.ReductionMapConstruction in
theorem good_combined_point_weighted_gather {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c cH c'' c' : ℕ} {B : ℝ}
    (hRegular30 : RationalApproximantFamilyExists L (c + 10) cH) (S : ApproximationScaleConditions w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, ShiftChainCondition w sc c B m (a i)) (hq : ∀ i, IsAdmissibleExtension w sc m (q i))
    (hX : ∀ i, Uniform2 (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.galoisIntegerLift 1 (X i))
      (coneSum Finset.univ fun i => κ i • ReductionMapConstruction.evalOrZero hRegular30 S (a i) (q i) (X i)) := by
  classical
  have hT := S.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨hThetaCoords, hdc, hCLogT⟩ := S.card_le_pow_two_of_fixed_squares
  have hDNonneg : 0 ≤ w.supportedSet := by linarith
  have hGood : ∀ i, Good w sc c B (a i) (q i) := fun i => is_growth_function_of_shift_chain (ht i) (hq i)
  have hDepthValid : ∀ i β, IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a i β) := fun i β => by
    rw [InfiniteDepthScaling.depth_n_of_bounds (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, hTSpec⟩ := ht i
    exact (hTSpec β).1
  have hω : w.Support2 (InfiniteDepthScaling.depth sc m).ω := S.thin.supported4
  obtain ⟨-, -, -, -, hBoundSpec⟩ := AbsPowBoundLemmas.scale_parameter_bounds hT S.hOneLeB2 S.hc S.hCLe14 S.hc' S.hBTPowLe
  have hEstimate := AbsPowBoundLemmas.degree_volume_le_Lambda hT S.hOneLeB2 hThetaCoords hdc hCLogT S.hCLe14 S.hc' S.hBTPowLe
  have hInvNonneg : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have hHundredLeT : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ hOneLeT5 (by omega))
  have hInvLe : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hHundredLeT
  have hExistsJ : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.RationalApproximantFamily (InfiniteDepthScaling.depth sc m).ω p.2 (q p.1) (InfiniteDepthScaling.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.supportedSet * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (InfiniteDepthScaling.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (jets hRegular30 S (hGood p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨firstJ, hJ1⟩ := ApproximantRescaling.exists_approximant_of_depth_le w (decreasing_of_growth (hGood i) β) (find_depth_le (hGood i) (ht i) (hq i))
      (jets hRegular30 S (hGood i) β)
    obtain ⟨secondJ, hJ2⟩ := ApproximantRescaling.exists_scaled_approximant w (e₁ := (sc.T ^ (c + 10))⁻¹) firstJ (hDepthValid i β) (κ i) (hκ i) hω
      hInvNonneg (one_le_pow₀ hOneLeT5) (by have := S.hOneLeB2; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)) (by positivity) hEstimate
    obtain ⟨monoWitness, hMono⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.supportedSet * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (InfiniteDepthScaling.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) secondJ
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact hBoundSpec) (by linarith)
    exact ⟨monoWitness, fun Z => by rw [hMono, hJ2 Z, hJ1]⟩
  choose J hJY using hExistsJ
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let supportSet : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ supportSet, a' p = 0 := fun p hp => by simpa [supportSet] using hp
  have hs : ∀ p, IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a' p) := fun p => (hDepthValid p.1 p.2).smul (κ p.1)
  have hN : (supportSet.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : supportSet.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, card_aut_eq_card_D] at h1
    calc (supportSet.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans hCLogT) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := AbsPowBoundLemmas.error_budget_bound_variant (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have hOneLeRatio : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) hOneLeT5
    have h2 := one_le_pow₀ (n := c + 10) hOneLeT5
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.supportedSet * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.hOneLeB2
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hDNonneg (by positivity)) (Real.log_nonneg hOneLeRatio))
  have hEstimate2 := GoodPointAssembly3.isGoodCombinedPoint_boxSum2 w (sc := InfiniteDepthScaling.depth sc m) hω supportSet ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.eEq]; exact hε) (by show _ ≤ sc.e; rw [S.eEq]; exact he)
    (fun h1 => by
      show GoodPointAssembly3.budgetCondition _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.eEq, S.hGEq17]
      exact AbsPowBoundLemmas.parameters_satisfy_budget hT S.hOneLeB2 hThetaCoords hdc hCLogT (by exact_mod_cast h1) hN S.hCLe14 S.hc' S.hBTPowLe)
    X hX
  have hBoxSumEq : (coneSum Finset.univ fun i => κ i • ReductionMapConstruction.evalOrZero hRegular30 S (a i) (q i) (X i)) =
      coneSum Finset.univ fun γ => coneSum Finset.univ fun τ' =>
        if h : (γ, τ') ∈ supportSet then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [eval_of_admissible hRegular30 S (hGood γ), AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.smul_box_sum]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ supportSet
    · rw [dif_pos hl, hJY (γ, τ')]
      have hANeZero : a γ τ' ≠ 0 := by
        intro h0
        simp only [supportSet, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg hANeZero]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [supportSet, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, AuxiliaryTheory.MetricCone.zero_smul2]
      · rw [if_pos ha, AuxiliaryTheory.MetricCone.smul_zero2]
  rw [hBoxSumEq]
  exact hEstimate2

open ZetaTheory.RealizationSystem.ReductionMapConstruction in
def gatheringOfFinitePlace {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c cH c'' c' : ℕ} {B : ℝ} (hRegular30 : RationalApproximantFamilyExists L (c + 10) cH)
    (S : ApproximationScaleConditions w sc c cH c'' c' B) : RealizationSystem w sc c B where
  evalOrZero := ReductionMapConstruction.evalOrZero hRegular30 S
  eqv := by intro m q _ a ht hq; exact reduce_eqv hRegular30 S ht hq
  outputNode := by intro m q _ a X ht hq hX; exact reduce_inFixedPolar hRegular30 S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact reduce_fixedByStabilizer hRegular30 S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact reduce_pathApproximation hRegular30 S X ht hq hX
  zero := by intro q _ X; exact eval_zero_profile hRegular30 S q X
  hApproximation8 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact good_combined_point_weighted_gather hRegular30 S m a q X κ hν ht hq hX hκ

theorem exists_gathering_of_band_approximants (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (scale11 : InfiniteDepthScaling) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.HasVanishingLift scale11.ω ⌊scale11.lo⌋₊ (scale11.T ^ c')⁻¹ → scale11.Y ≤ 2 * scale11.lo → scale11.lo = (⌊scale11.lo⌋₊ : ℝ) →
      100 ≤ T' → w.supportedSet ^ 10 ≤ T' → T' ^ c' ≤ scale11.T → 1 ≤ n' → (n' : ℝ) * Real.log scale11.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ scale11.lo → (B * T') ^ c' ≤ scale11.ω.Λ →
      ∃ (c'' : ℕ) (sc : InfiniteDepthScaling), c'' ≤ c' ∧ sc.ω = scale11.ω ∧ sc.lo = scale11.lo ∧ sc.Y = scale11.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (RealizationSystem w sc c B) := by
  obtain ⟨cH, hRegular30⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w scale11 T' n' B hThin hY hlo hT hcLarge hTLeSq hn hNormY hB hTLeB hΛ
  have hOneLeT5 : (1 : ℝ) ≤ T' := by linarith
  have hTPos : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, hSqrtLe, hAuxBound, hsAux, -⟩ := AbsPowBoundLemmas.scale_parameter_bounds (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : InfiniteDepthScaling := ⟨scale11.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    scale11.lo, scale11.Y, scale11.bounded2, hn, hNormY, hT, hsAux, inv_pos.2 (pow_pos hTPos _), hs1, inv_pos.2 (pow_pos hTPos _),
    hSqrtLe, hAuxBound⟩
  have hOneLeExp : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have hCHBound : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have hTPowLe : T' ^ cH ≤ scale11.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ hOneLeT5 hCHBound
    have h2 : (1 : ℝ) ≤ scale11.T := (one_le_pow₀ hOneLeT5).trans hTLeSq
    exact (h1.trans hTLeSq).trans (le_self_pow₀ h2 (by omega))
  have S : ReductionMapConstruction.ApproximationScaleConditions w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, hundred_le_T := hT, scale_le_S := hcLarge
      thin := ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.mono w (inv_anti₀ (pow_pos hTPos _) hTPowLe) hThin
      lowerBound4 := hlo, tauLe := hY, hOneLeB2 := hB, hBPowLe := hTLeB, hBTPowLe := hΛ, eEq := rfl, τ_eq := rfl, hGEq17 := rfl
      hCLe14 := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨gatheringOfFinitePlace hRegular30 S⟩⟩

end ZetaTheory.RealizationSystem
