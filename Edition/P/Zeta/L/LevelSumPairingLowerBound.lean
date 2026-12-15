/- Reading edition
From a uniform configuration lower bound, derives that a weighted sum of level values,
scaled by a block constant, lower bounds a pairing against the decreasing ladder.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.S.ScaleConditionsConstruction
public import P.Zeta.B.BusemannIntegerLiftStability
public import P.Zeta.F.FactorizationDigitCoupling

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_ge_weighted_level_sum (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ δ : ℝ,
    (∀ F : E.DescentStepData, E.liftStable F.m F.r δ (E.weight3 F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.gatheredWeight (E.S.nu2 (E.piSuffixProd F.σ F.r F.X.baseCoord7))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : WeightProfile L) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.index7 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.bandScale i)) →
      E.SizeParams m (E.weight3 v) q → E.liftStable m r δ (E.weight3 v) → E.AdmissibleModulus m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.bandWidth * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weight3 v) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := ScaleLadderBuilder.exists_scale_conditions (L := L)
  obtain ⟨cM, hM⟩ := BusemannLiftStability.busemann_low_digits_sum_stability (L := L) k
  refine ⟨max (max cS cM) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' hRLtMCast hMLeZ hQAux12 hi hAnalytic hAnalyticAux hScale hRewriteAux hInputAux
    hAlphaSome hSizeP hWeightCondition hContextValid hUpsilonBound hX => ?_⟩
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hValid := E.width_params_exist.1.2
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hValid.2.2.1
  have hBetaNonneg : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one hOneLeBeta
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.piSuffixProd σ 0 X = 0 := by simp [ZeroDensityData2.piSuffixProd]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [ImportedHeightTransferSite.nu2, ImportedHeightTransferSite.b, IndexSet.center_zero, IndexSet.busemann_origin]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hBetaNonneg (inv_nonneg.mpr (pow_nonneg hZPos.le k))
    linarith
  obtain ⟨S, hP, hUpsLe, hr, hSValid, hSAux, hNonneg, hAlgInj, hAct, hAU, hTermLeSup, hSupAux, hUle, hULower, hUSub, htop, hOmegaBound⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 hRLtMCast hMLeZ hQAux12
      hSizeP.2.2.2.2 hContextValid hUpsilonBound
  obtain ⟨Lt, hLtSpec⟩ := FactorizationCoupling.exists_digit_coupling_with_error_bound S hSValid X hX
  let F : E.DescentStepData :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, hOneLeM6 := hm1,
      mLeN := hmm', r_le := hRLtMCast, hMPrimeLeZ := hMLeZ, hMPrimeLeN := hQAux12, hIndexLt4 := hi, hAnti2 := hAnalytic, sigma_le := hAnalyticAux,
      shift_zero6 := hScale, hAlphaZeroFrom := hRewriteAux, hAlphaLeSigma2 := hInputAux, hAlphaStep := hAlphaSome, hPEq8 := hP, hUpsilonEq := hUpsLe, r_eq := hr,
      initialSizeParams := ⟨hSizeP.1, hSizeP.2.1, hSizeP.2.2.1, hSizeP.2.2.2.1, hNonneg⟩,
      sizeParams := ⟨hSizeP.1, hSizeP.2.1, hSizeP.2.2.1, hSizeP.2.2.2.1, hAlgInj⟩,
      adm := hAct, hUpperAdmissible := hAU, side := hTermLeSup, hOmegaSide := hSupAux, hUpsilonMulLeN := hUle, hFrameDetLower := hULower, hUpsilonOmegaLe := hUSub,
      top_le := htop, omegaUpsilonLe := hOmegaBound }
  have hFSpec := hF F hWeightCondition
  have hLtNondegenerate : Uniform2 Lt.baseCoord7 := (nondegenerate_pair_iff.mp Lt.exists_uniform_multiplier_of_lifts).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.primeBound
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.depth6 := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ hOneLeZ (by omega)) h
  have hTLeLo : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.depth6 := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans hValid.2.2.2.1)
  have hUpsilonCastEqPow : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ]
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := hOneLeT.trans hTLeLo
  have hCardDLeUpsilon : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [hUpsilonCastEqPow]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans hTLeLo)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.hLoLower
  have hOneLeUpsilon : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [hUpsilonCastEqPow]; exact hOneLeLo.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.hLoLower)
  have hpr : prob (fun o => E.w.galoisIntegerLift 1 X o ≠ E.w.galoisIntegerLift 1 Lt.baseCoord7 o) ≤ (E.Υ : ℝ)⁻¹ := by
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hQLeOmega : (q : ℝ) ≤ S.Ω := by exact_mod_cast hSValid
    have hOmegaPos : (0 : ℝ) < S.Ω := lt_of_lt_of_le hQPos hQLeOmega
    have hPPowMulUpsilonSqLeQ : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hContextValid.2.1
    calc prob (fun o => E.w.galoisIntegerLift 1 X o ≠ E.w.galoisIntegerLift 1 Lt.baseCoord7 o)
        ≤ prob (fun o => ∃ j, (Lt.baseCoord7 o j).val ≠ (X o j).val) := by
          refine FiniteProbability.prob_mono fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := hLtSpec
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have hPowPos12 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ hOmegaPos (by positivity)]
          have := mul_le_mul hCardDLeUpsilon (hPPowMulUpsilonSqLeQ.trans hQLeOmega) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have hPowPos12 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have hUpsilonNeZero : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have hMEstimate := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.weight3 v) σ X Lt.baseCoord7
    hSizeP F.sizeParams hX hLtNondegenerate (le_trans (by exact_mod_cast hRLtMCast) hMLeZ) hAnalytic hAnalyticAux hScale hpr
  have hTwoInvLe : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hZPos.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith [E.hundred_le]
    nlinarith
  have hab := (abs_le.mp hMEstimate).1
  have hBetaInvPowStep : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hTwoInvLe hBetaNonneg
  change E.bandWidth * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.evalOrZero (E.weight3 v) S.Ω Lt.baseCoord7) (E.S.nu2 (E.piSuffixProd σ r Lt.baseCoord7)) at hFSpec
  linarith

end ZetaTheory.ZeroDensityData2

end
