/- Reading edition
`FilterLift` states that there is `c₀` such that for every `ce` with `c₀ ≤ ce`, there are `C` and
`c` with `8 ≤ C` and `2 ≤ c` for which the stated `ScaleConditions2`, `GridParameters`, scale, and
parameter bounds yield a nonempty `𝓔`, injectivity of `gridLiftInt 𝓔 N`, and an entry bound. For
`R` in the stated range, it also gives `TransferCertificate.ControlledApprox`,
`TransferCertificate.AsympMonotone`, and the `Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁))` bound.
`filterLift_of_hypotheses` derives `FilterLift` from `FilterStatement` and
`ZeroEstimates.BandApproximantExists`. Warnings: `hKappaLe2` states `(κ : ℝ) ≤ Θ`, not `κ ≤ 2`.
`hLogNLe3` states `Real.log N ≤ Θ`. `hOneLe29` states `1 ≤ k`. `threshold_le_half` states `sc.T ≤
sc.G`, not a bound by one half. `hAtomCount` bounds entries, not a count. `hCongr` produces the
`TransferCertificate.AsympMonotone` component, not a congruence. `hMatrixDef` states nonemptiness
of `𝓔`, not a matrix definition.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.F.FilterLiftAssembly
public import P.Zeta.T.TwoModulusFilterBound
public import P.Zeta.A.AsymptoticMonotoneLift
public import P.Zeta.A.AsymptoticMonotoneStep
public import P.Zeta.A.ApproximantSupply

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def FilterLift : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (gridLiftInt 𝓔 N) ∧
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        TransferCertificate.ControlledApprox (simplexFamily (w := w) 𝓔 N ϖ R) (TransferCertificate.reweight (5 * m : ℝ≥0) id (truncatedSimplexFamily 𝓔 N ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) ∧
        TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
              (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
              (C * m ^ 3 * √(ε * κ) + PrimePowerApproximation.lowDigitSum sc 7))

set_option maxHeartbeats 800000 in
theorem filterLift_of_hypotheses (hF : FilterStatement) (hH : ZeroEstimates.BandApproximantExists) : FilterLift := by
  obtain ⟨fData, cF, hFs⟩ := hF
  obtain ⟨asympMonotoneFirstConst, asympMonotoneSecondConst, hCongr⟩ := Supply.asympMonotone_of_large
  obtain ⟨keyConst, rankConst, hrank⟩ := Supply.exists_consts_truncated_span_asymp
  obtain ⟨ConeClosureDefinability, hBoxCompat, stage_bound⟩ := Supply.asympMonotone_with_aux_modulus
  obtain ⟨cN, hmono⟩ := Supply.digitShift_le_two_moduli
  obtain ⟨supportConst, hHSpec4⟩ := Supply.isGoodModulus_of_bounds hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = fData + (keyConst + ConeClosureDefinability) * (fData + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + asympMonotoneFirstConst + keyConst + ConeClosureDefinability + fData + 10 := ⟨_, rfl⟩
  obtain ⟨cr, hCrDef⟩ : ∃ cr : ℕ, cr = rankConst + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + asympMonotoneSecondConst + hBoxCompat + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + supportConst := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := hHSpec4 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g hRBound hDense hG hGPowLeLambda he hT ε Θ m κ hε hEpsLeOne hη hκ hm hmn hMLeTheta hKappaLe2 hInvEpsLe hY hΘ hThetaLowerAux hThetaLeT ϖ i₀ kl logTwoSteps hCeil hKH hϖ
    hKTwoEqCeil hKlEqCeil N _ hN hLogNLe3
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hBalance : ∀ j, j ≤ K → ScaleConditions2 j sc g := fun j hj => ZeroEstimates.ScaleConditions2.mono hj hRBound
  have hThetaPowLeT : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hOneLeTheta hj).trans hThetaLeT
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := hDense.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) hOneLeT
  have hBetaTPowLeG : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ hOneLeBetaT hj).trans hG
  have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans hOneLeT sc.threshold_le_half
  have hGPowLeLambda4 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ hOneLeG hj).trans hGPowLeLambda
  have hDLeTheta : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) hThetaLowerAux
  have hThetaPowThousandCLeT : Θ ^ (1000 * C) ≤ sc.T := hThetaPowLeT _ (by omega)
  have hFourThetaLeT : 4 * Θ ≤ sc.T := by
    have h2 := hThetaPowLeT 2 (by omega)
    nlinarith only [h2, hΘ]
  have hThetaLeTRoot : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := Supply.pow_le_rpow_inv (j := 1) (r := 2000) hOneLeTheta hThetaLeT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hThetaAux := Supply.rpow_add_log_le_rpow hΘ hThetaLeT (by omega)
  have hLogYLeTheta : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hTenLeInvEps : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε hEpsLeOne
    norm_num at h
    linarith
  have hInvEpsSqLeKappa : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hOneLeKappa : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) hInvEpsSqLeKappa
  have hOneLeEpsKappa : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hInvEpsSqLeKappa hε.le, h1, hTenLeInvEps]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr hOneLeEpsKappa
  have hOneLeC : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hOneLeKappaMulM : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneLeKappa hm1
  have hOneLeKappaMulMPowC : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ hOneLeKappaMulM
  have hOneLePowProd : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeC) hOneLeKappaMulMPowC
  have hOneLeCDivEps : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [hOneLeC, hEpsLeOne]
  have hKappaMLe : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [hMLeTheta, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul hKappaLe2 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine hKappaMLe.trans ?_
    have h := Supply.pow_le_rpow_inv (j := 3) (r := 1000) hOneLeTheta hThetaLeT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hTPowCLeN : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hOneLeCDivEps
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 hOneLeKappaMulMPowC)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hOneLeT hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ hOneLeCDivEps (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hOneLeKappaMulMPowC
      _ ≤ N := hN
  obtain ⟨𝓔, hMatrixDef, hinj, hAtomCount, hImportedBound⟩ := hFs w sc g (hBalance cF (by omega)) (hBetaTPowLeG cF (by omega)) (hGPowLeLambda4 cF (by omega)) hT
    ε Θ m κ hε hEpsLeOne hη hκ hmn hMLeTheta hKappaLe2 hInvEpsLe hLogYLeTheta hΘ (hDLeTheta fData (by omega)) (hThetaPowLeT cF (by omega)) ϖ i₀ kl logTwoSteps hCeil hKH hϖ hKTwoEqCeil hKlEqCeil
    N (hNF fData (by omega) cF m (by omega) le_rfl) hLogNLe3 m hm le_rfl
  have hsz' : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (hAtomCount x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ hOneLeKappaMulM (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show fData ≤ C by omega)
  refine ⟨𝓔, hMatrixDef, hinj, hsz', fun R hR1 hRAux => ?_⟩
  have hVarpiMulThetaPowLeR : (ϖ : ℝ) * Θ ^ fData ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTheta (by omega)) ϖ.2) hR1
  obtain ⟨hControlledApprox, hsupp⟩ := hImportedBound R hVarpiMulThetaPowLeR hRAux
  have hTPowLeN : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ hOneLeT hj).trans hTPowCLeN
  have hMain9 := hCongr C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (hBalance K₀ (by omega)) hT hε hκ hMLeTheta hKappaLe2 hΘ hThetaLowerAux
    (hThetaPowLeT K₀ (by omega)) hϖ hR1 hRAux hinj hsz' hLogNLe3 (hTPowLeN K₀ (by omega))
  refine ⟨hControlledApprox, hMain9, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have hTLeCeil : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have hCeilNeZero : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr hTPos).ne'
  have hCeilLeTSq : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one hTPos.le
    rw [← ht] at h
    nlinarith only [h, sc.hundred_le_T]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ hTPos.le hTLeCeil a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hCeilLeTSq a⟩
  have hNOneMulTPowLeN : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLePowProd) (pow_le_pow_right₀ hOneLeT hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have hNOneBound : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hOneLeT hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ hOneLeCDivEps hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ hCeilNeZero)⟩
  have hNOneMulTPowLeQ : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hOneLeT hj).trans (htp _).1) (by positivity)
  have hQLeNOneMulTPow : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have hQMulTTenLeN : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := hNOneMulTPowLeN _ (by omega)
  have hQLeN : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)) hQMulTTenLeN
  have hNOneLeQ : (N₁ : ℝ) ≤ Q := by simpa using hNOneMulTPowLeQ 0 (by omega)
  have hLogQLeTheta : Real.log Q ≤ Θ := (Real.log_le_log (Supply.natCast_pos2 Q) hQLeN).trans hLogNLe3
  have hLogQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := hLogQLeTheta.trans hThetaLeTRoot
  obtain ⟨τ, hTauDef2⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have hTElevenPos : 0 < sc.T ^ 11 := by positivity
  have hTauNonneg : 0 ≤ τ := by rw [hTauDef2]; positivity
  have hKappaMLeT : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    hKappaMLe.trans ((hThetaPowLeT 3 (by omega)).trans (le_self_pow₀ hOneLeT (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [hTauDef2]; exact (div_le_one hTElevenPos).mpr hKappaMLeT
  have hKappaMulSuccMulNOneLeTauQ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [hTauDef2, div_mul_eq_mul_div, le_div_iff₀ hTElevenPos]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (hNOneMulTPowLeQ 11 (by omega)) (by positivity)
  have hTauMulThetaPowLeOne : τ * Θ ^ C ≤ 1 := by
    rw [hTauDef2, div_mul_eq_mul_div, div_le_one hTElevenPos]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := hThetaPowLeT _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ hOneLeT (by norm_num)
  have hkp := Supply.offset_le_two hTauNonneg hτ₁ hTauMulThetaPowLeOne
  have hTenDivEpsPowMulTPowLeNOne : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := hNOneBound 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have hLogNOneLeQuarterT : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (Supply.natCast_pos2 N₁) hNOneLeQ).trans (by linarith only [hLogQLeTheta, hFourThetaLeT])
  have hSupAtQ : Supply.IsGoodModulus w sc g i₀ kl logTwoSteps m Q :=
    hsup c (by omega) w sc g (hBalance supportConst (by omega)) hDense hG he hT Θ ε i₀ kl logTwoSteps m hΘ hThetaLeT hY hε hEpsLeOne hInvEpsLe hη hCeil hKH hKTwoEqCeil
      hKlEqCeil hmn Q (hTenDivEpsPowMulTPowLeNOne.trans hNOneLeQ) (by linarith only [hLogQLeTheta, hFourThetaLeT])
  have hsq : Supply.IsGoodModulus w sc g i₀ kl logTwoSteps m N₁ :=
    hsup c (by omega) w sc g (hBalance supportConst (by omega)) hDense hG he hT Θ ε i₀ kl logTwoSteps m hΘ hThetaLeT hY hε hEpsLeOne hInvEpsLe hη hCeil hKH hKTwoEqCeil
      hKlEqCeil hmn N₁ hTenDivEpsPowMulTPowLeNOne hLogNOneLeQuarterT
  have h0 : ∀ cells : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (cells α)) →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
        (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (cells α).toStructuralData)) ((fData : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun cells hCellBounds => hsupp Q hQMulTTenLeN ((hNOneBound fData (by omega) cF m (by omega) le_rfl).trans hNOneLeQ)
      (fun α Q₀ _ h₁ h₂ => Supply.box_approx_nonempty hKH le_rfl hSupAtQ α Q₀ h₁ h₂) cells hCellBounds
  have hLowDigitSevenBounds := Supply.lowDigitSum_pos_le_one sc 7
  have hbase : 0 ≤ (fData : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps β), (∀ β, PrimePowerApproximation.CellApproximationBounds (ζ₂ β)) →
      Le (translate5 (k := k) 𝓔 N (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
        (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ₂ β).toStructuralData)))
        (((keyConst : ℝ) + ConeClosureDefinability) * ((fData : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * PrimePowerApproximation.lowDigitSum sc 7)) := by
    intro k hKLtM ζ₂ hζ₂
    have hSuccMulLowDigitNonneg : 0 ≤ ((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 7 := by have := hLowDigitSevenBounds.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | hOneLe29
    · have h := stage_bound C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (logTwoSteps := logTwoSteps) (hBalance K₀ (by omega)) hT hε hκ
        hMLeTheta hKappaLe2 hΘ hThetaLowerAux (hThetaPowLeT K₀ (by omega)) hϖ hR1 hRAux hinj hsz' hLogNLe3 (hTPowLeN K₀ (by omega)) hThetaPowThousandCLeT hm
        (hNOneMulTPowLeN K₀ (by omega)) hMain9 ζ₂ hζ₂
      refine TransferCertificate.le_mono_error2 h ?_
      have hStageConstLeSum : (ConeClosureDefinability : ℝ) ≤ (keyConst : ℝ) + ConeClosureDefinability := le_add_of_nonneg_left (Nat.cast_nonneg keyConst)
      exact mul_le_mul hStageConstLeSum (le_add_of_nonneg_left hbase) hSuccMulLowDigitNonneg (by positivity)
    · have hKLeM : (k : ℝ) ≤ m := by exact_mod_cast hKLtM.le
      have h := Supply.filterLift_assembly         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hOneLeC (hBalance K₀ (by omega)) (hBetaTPowLeG cF (by omega)) (hGPowLeLambda4 cF (by omega)) hT hε hEpsLeOne hη hκ hOneLeKappa hmn
        hMLeTheta hKappaLe2 hInvEpsLe hLogYLeTheta hΘ hThetaLowerAux (hThetaPowLeT K₀ (by omega)) hThetaPowThousandCLeT hCeil hKH hϖ hKTwoEqCeil hKlEqCeil hinj hsz' hLogNLe3 (hTPowLeN K₀ (by omega)) hR1 hRAux
        hMain9 hN₁ (hNOneBound fData (by omega) cF k (by omega) hKLtM.le) hsq hOneLe29 hKLtM ζ₂ hζ₂
      refine TransferCertificate.le_mono_error2 h ?_
      have hKeyConstLeSum : (keyConst : ℝ) ≤ (keyConst : ℝ) + ConeClosureDefinability := le_add_of_nonneg_right (Nat.cast_nonneg ConeClosureDefinability)
      exact mul_le_mul hKeyConstLeSum (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (Supply.iteratedTierProfile g i₀ kl logTwoSteps m m α.2), ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : CoordIndex2 κ m => Supply.exists_row_approximant (kl := kl) hKH hSupAtQ m α.2
    exact ⟨ζ₁, hζ₁⟩
  have hCombinedBound := Supply.digitShift_le_combine_moduli hmn hKH hT hThetaAux hcard hSupAtQ hsq (hNOneMulTPowLeQ 10 (by omega)) hLogQLeTRoot hMain9 hTauNonneg hτ₁ hKappaMulSuccMulNOneLeTauQ
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn hKH hThetaAux hSupAtQ (hNOneMulTPowLeQ cN (by omega)) hLogQLeTRoot ζ₁ ζ hζ₁ hζ hCombinedBound hMain9 hTauNonneg hτ₁ hKappaMulSuccMulNOneLeTauQ
  refine TransferCertificate.le_mono_error2 hfin ?_
  have hLowDigitSixBound := Supply.lowDigitSum_mul_rpow_le_one (sc := sc) (k := 6) (by norm_num)
  have hLowDigitTwoBound := Supply.lowDigitSum_mul_rpow_le_one (sc := sc) (k := 2) (by norm_num)
  have hLowDigitSixPos := (Supply.lowDigitSum_pos_le_one sc 6).1
  have hDigitBound2 := (Supply.lowDigitSum_pos_le_one sc 2).1
  have hSqrtKappaSuccLeTRoot : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hOneLeKappa, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := Supply.pow_le_rpow_inv (j := 3) (r := 2000) hOneLeTheta hThetaLeT (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := hKappaMLe
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have hLowDigitSixMulSqrtLeOne : PrimePowerApproximation.lowDigitSum sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hSqrtKappaSuccLeTRoot hLowDigitSixPos.le).trans hLowDigitSixBound
  have h2 : PrimePowerApproximation.lowDigitSum sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hSqrtKappaSuccLeTRoot hDigitBound2.le).trans hLowDigitTwoBound
  have hCLarge2 : 2 * (fData : ℝ) + 2 * ((keyConst : ℝ) + ConeClosureDefinability) * ((fData : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * fData + 2 * (keyConst + ConeClosureDefinability) * (fData + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact Supply.constant_absorption_le hCLarge2 hm1 hs1 hLowDigitSevenBounds.1.le hLowDigitSevenBounds.2 (by positivity) hLowDigitSixMulSqrtLeOne (by positivity) h2 (Real.sqrt_nonneg _) hkp

end ZetaTheory.BlockIndex3
