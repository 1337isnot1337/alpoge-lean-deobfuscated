/- Reading edition
Proves two numeric bounds, low_digit_sum_six_le_neg_rpow and sqrt_four_delta_le_theta_pow, and
then exists_constants_cone_eval_approx. Assuming BlockIndex3.MainApproximation and
ZeroEstimates.BandApproximantExists, that theorem produces c₀ such that for every ce ≥ c₀ and
every A there are C and c with the following property. For all w, sc, and g satisfying
ScaleConditions2 c₀ sc g, GridParameters c sc g sc.T, (g.β * sc.T) ^ c ≤ sc.G,
PrimePowerApproximation.isAdmissible2 sc, sc.G ^ c ≤ sc.ω.Λ, and sc.e = (sc.T ^ ce)⁻¹, and for
all Θ, r, and k with 1 ≤ r, k ≤ r, r ≤ sc.n, (r : ℝ) ≤ Θ, 100 ≤ Θ, Θ ^ c ≤ sc.T,
sc.n * Real.log sc.Y ≤ Θ, Real.log (g.β * sc.T) ≤ Θ, and g.η ≤ 1 / 10, and for all ϖ and i₀
with ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀, i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K, and
(ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)), and for all f with f i ≤ sc.n and with f i ≠ 0
implying i < g.K and g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ), the conclusion is
sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) over P of ApproxLe (Θ ^ (-(A : ℝ))) between
conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k
(IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P and the
function E ↦ hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E). Warning: despite
its name, g.schemeTensor i is used here as a set contained in that interval, not as a tensor.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.SaturatedEvalBudgetConeApprox
public import P.Zeta.B.BudgetConeEvaluationApprox
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.Zeta.U.UnitIndexReindexTransfer
public import P.Zeta.L.LevelProfileGramBound
public import P.Zeta.G.GridWeightSumSupport

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeEvalApprox
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

private theorem low_digit_sum_six_le_neg_rpow {sc : InfiniteDepthScaling} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (hThetaPow2 : Θ ^ c ≤ sc.T) : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hThetaPos : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans hThetaPow2
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul hThetaPos.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold PrimePowerApproximation.lowDigitSum
  rw [Real.rpow_neg hTPos.le, Real.rpow_neg hThetaPos.le]
  exact inv_anti₀ (by positivity) h2

private theorem sqrt_four_delta_le_theta_pow {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (hDeltaNonneg : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have hThetaPos : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg hThetaPos.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul hThetaPos.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg hThetaPos.le, ← Real.rpow_add hThetaPos]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with huEq
  have hu0 : 0 < u := Real.rpow_pos_of_pos hThetaPos _
  have hDeltaLeUSqMulInvThetaPow : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have hTenThousandLeThetaSq : 10000 ≤ Θ ^ 2 := by nlinarith
    have hThirtySixLeThetaPowFour : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right hThirtySixLeThetaPowFour (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem exists_constants_cone_eval_approx (hTS : BlockIndex3.MainApproximation) (hBandApproximantExists : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) fun P =>
        ApproxLe (Θ ^ (-(A : ℝ))) (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P)
          (fun E => hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := saturatedEval_approx_budgetCone_theta hTS hBandApproximantExists
  obtain ⟨c₂, h₂⟩ := saturated_eval_approx_budget_cone
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn hRCastLeTheta hHundredLe hThetaPow2 hNormY hβ hη ϖ i₀ hC hK hϖ f hf ht
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hW.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeBetaMulT).trans hG
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTwoLeMax : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hScaledExponentLeMax : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ hOneLeBetaMulT h).trans hG
  have hGPowLeLambdaOfLeMax : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ hOneLeG h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneLeTheta h).trans hThetaPow2
  have hScaleSpecOfLeMax : ∀ c', c' ≤ max c₁ c₂ → ScaleConditions2 c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT h)), hR.1.2⟩, GridParameters.antitone_exponent2 hR.2 hOneLeT h⟩
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by omega)) hThetaPow2
  obtain ⟨hNLeTheta, hVarpiPos, hP⟩ := GridWeightSumFacts.window_hypotheses_bundle w.uniform_zilber_pink_of_reduction hTwoLeMax hW hRCastLeTheta hThetaLeT hNormY hK hϖ hf ht
  generalize hm : r - k = m
  have hMAddKEqR : m + k = r := by omega
  obtain ⟨δ, kl, hDeltaNonneg, hDeltaLeThetaNegRpow, hDeltaKlSpec⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.ForMostGoodPrimes δ fun P => ApproxLe δ (hkLe4 sc.n ϖ m k g f P)
        (budgetConePrimeEval (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨PrimePowerApproximation.lowDigitSum sc 6, 0, Real.rpow_nonneg hTPos.le _, low_digit_sum_six_le_neg_rpow A hOneLeTheta hScaledExponentLeMax hThetaPow2,
        h₂ w sc g (hScaleSpecOfLeMax c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (hGPowLeLambdaOfLeMax c₂ hc₂) Θ _ h1 hrn hRCastLeTheta hHundredLe (mΘ c₂ hc₂) hNormY hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (hScaleSpecOfLeMax c₁ (le_max_left _ _)) (GridParameters.antitone_exponent2 hW hOneLeT hc₃) (mG c₃ hc₃) hT (hGPowLeLambdaOfLeMax c₃ hc₃) he Θ r m k hpos
          hMAddKEqR hrn hRCastLeTheta hHundredLe (mΘ c₃ hc₃) hNormY hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have hSelfPairingBound : ∀ P ∈ sc.ω.S, tableGram (P : ℕ) sc.n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) ≤
      72 * Θ ^ 4 := by
    intro P hPMem
    obtain ⟨-, hB, -⟩ := hP P hPMem
    refine (GridWeightSumFacts.gram_levelProfile_le hB hMAddKEqR).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) hNLeTheta hNCastNonneg (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold PrimeWeights2.ForMostGoodPrimes at hDeltaKlSpec ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (hDeltaKlSpec.trans (hDeltaLeThetaNegRpow.trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by push_cast; linarith))))
  intro P hPMemFilter
  simp only [Finset.mem_filter] at hPMemFilter ⊢
  refine ⟨hPMemFilter.1, fun hQ => hPMemFilter.2 ?_⟩
  obtain ⟨hPCondition, hB, hPAux⟩ := hP P hPMemFilter.1
  have hA := GridWeightSumFacts.saturated_approx_budget_transfer (w := w) hMAddKEqR hrn (sc.ω.primeGe P hPMemFilter.1) hPCondition sc.one_le_n hVarpiPos hB hPAux hDeltaNonneg hQ
  exact fun E E' hu => (hA E E' hu).trans (sqrt_four_delta_le_theta_pow A hHundredLe (hSelfPairingBound P hPMemFilter.1) hDeltaNonneg hDeltaLeThetaNegRpow)

end ZetaTheory.Full2.ConeEvalApprox
