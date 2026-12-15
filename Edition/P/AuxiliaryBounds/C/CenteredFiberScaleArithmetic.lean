/- Reading edition
Establishes scale inequalities controlling accumulated errors and integer step sizes,
together with a distance estimate comparing a normalized centered generic fiber to a
scaled element.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.E.EndomorphismOrderUpperBound
public import P.AuxiliaryBounds.P.ProjectedDistanceForCongruentShifts
public import P.AuxiliaryBounds.H.HeightApproximationFromBandApproximant
public import P.AuxiliaryBounds.S.SmallDistinctIntegerLabels
public import P.ZeroEstimates.Q.QuantitativeErrorBudgetInequalities
public import P.AuxiliaryBounds.T.TruncatedAverageDistanceBound
public import P.AuxiliaryBounds.G.GradedExtensionAndShearOrderBounds
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.S.ScalingDecreasingProfilesAndGoodPoints
public import P.Auxiliary.V.ValuationPairingPrimeSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
namespace ScaleArithmetic
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem combined_size_pow_ten_le_lambda {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (hOneLeE4 : e ≤ 1 / t) (hM : t ≤ M) (hNormNonneg5 : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (hSizePos2 : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (hGDivEPowLeLambda : (G / e) ^ 20 ≤ Λ) (hMPowLeLambda : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have hPowNonneg8 : 0 ≤ M ^ (c' + 6) := by positivity
  have hOneLeMPow : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have hMPowLeHigher : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have hSqAddLe : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) hGNonneg
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have hSumNonneg : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS hSumNonneg (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have hScaledSumNonneg : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left hOneLeE4 (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have hMulGLeDiv : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hMulGLeDiv 10) (hP hm) (by positivity) (by positivity)
  have hLambdaLower3 : 0 ≤ Λ := le_trans (by positivity) hGDivEPowLeLambda
  have hProductLeLambda : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul hGDivEPowLeLambda hMPowLeLambda (by positivity) hLambdaLower3
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hLambdaLower3 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ hScaledSumNonneg hX 10
    _ ≤ Λ := hQ.trans hProductLeLambda

theorem accumulated_scale_error_le_half {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have hOneLeT : 1 ≤ t := by linarith
  have hOneLeTPow : 1 ≤ t ^ 61 := one_le_pow₀ hOneLeT
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have hTPowLower : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ hOneLeT (by norm_num)
    nlinarith
  have hTPowSplit2 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have hTPowPos : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hTPowPos, hTPowSplit2]
    nlinarith
  have hLambdaLower3 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hTPowNonneg : 0 ≤ t ^ 185 := by positivity
  have hTPowSplitSq : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have hKAddOneCubeLe : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ hLambdaLower3]
    have hSqAddLe : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have hDoubleTPowCube : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) hSqAddLe (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have hTSqLower : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem eight_mul_tau_quarter_le_half {t C τ e : ℝ} (ht : 100 ≤ t) (hCNonneg : 0 ≤ C) (hC : C ≤ t) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (hOneLeE4 : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have hTPos2 : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have hTSMulEqE : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hTPos2 (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have hSCubeLeOne : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have hCTauLeTSPow : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ hTauLower hTPos2.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' hSCubeLeOne (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem dist_centered_fiber_smul_le (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, IsDecreasingProfile sc.n (a α)) {betaScale2 lo hi : ℝ} {N : ℕ} [NeZero N] {X : SampleDomain → ZMod N}
    {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgNumbers β)] {U : ∀ β, SampleDomain → ZMod (AlgNumbers β)}
    (hT : 100 ≤ sc.T) (hTPowLeBeta4 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (hBetaTPowLeLambda : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (hBetaLeScale : g.β ≤ betaScale2) (hScaleLeBetaTSq : betaScale2 ≤ g.β * sc.T ^ 2)
    (hHiLeBetaTSq : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (hCountLeTPow : (k : ℝ) ≤ sc.T ^ 61) (hThreeLe7 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hBEqSmul : b = betaScale2.toNNReal • a) (hb : ∀ α, IsDecreasingProfile sc.n (b α))
    (hBLeBetaTSq : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hPrimeCondition3 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (hNLogPLeT : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (hBInterlacing : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hDiffSupport : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ} (hVNoneEq : V none = lift2 X) (hVU : ∀ β, V (some β) = lift2 (U β))
    (hVLoc3 : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (hCNInjective : Function.Injective cN) (hLogCNLeTSq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : LocalModels.Data2 w.A.M k) {R₀ : ℕ} (hRZeroEq : R₀ = ⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4) (hDegEq6 : ∀ v, D.g v = shear6 (cN v))
    (hRadiusEq4 : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (hCover18 : ∀ v, sc.ω.ForMostGoodPrimes (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Bounds5 (sc.τ / 4) E V → dist (w.A.restrictValue P (D.z v))
        (w.coneSum2 P sc.n b (rowShear2 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : SampleDomain → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (hcNNeU : ∀ v, cN v ≠ u₁)
    (hMostPrimes3 : sc.ω.ForMostGoodPrimes (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (hVDisagreeLeQuarter : prob (fun ω => V₁ ω ≠ lift2 X ω + u₁ * lift2 (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.IsGoodCombinedPoint sc a (fun α => α.elim V₁ fun β => lift2 (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u₁ : ℚ), 1)).center2) (betaScale2.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + betaScale2 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTLeSq : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowLeBeta4
  have hScaleNonneg6 : 0 ≤ betaScale2 := by linarith
  have hOneLeBetaTSq : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, hYBound⟩ := scaled_good_point_properties2 w sc hst hy hScaleNonneg6
  have hLambdaLower3 : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have hInvTPowNonneg : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hActivityMulGNonneg : 0 ≤ betaScale2 * sc.G := mul_nonneg hScaleNonneg6 hGNonneg
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have hPowNonneg8 : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have hTauLower : 0 ≤ sc.τ := sc.eps_pos.le
  have hTPowLeLambda : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ hBetaTPowLeLambda
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ hOneLeT5 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * betaScale2 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * betaScale2 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h6 : betaScale2 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have hBetaLeSixth : g.β ≤ g.β ^ 6 := le_self_pow₀ hOneLeBeta (by norm_num)
      calc betaScale2 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right hScaleLeBetaTSq (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right hBetaLeSixth (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [hRZeroEq]
    push_cast
    linarith
  have hScaledSumBound : (((k : ℝ) + 2) * ((betaScale2 * sc.G + R₀ + (g.β * sc.T) ^ c') + (betaScale2 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine combined_size_pow_ten_le_lambda (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.tPowInvPos sc.power_bound hM hScaleNonneg6
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.card_le2 ?_
    · calc betaScale2 ≤ g.β * sc.T ^ 2 := hScaleLeBetaTSq
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact hCountLeTPow.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact hBetaTPowLeLambda
  have hOptionElimEq : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => lift2 (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.ForMostGoodPrimes (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Bounds5 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.restrictValue P (betaScale2.toNNReal • y)) (w.coneSum2 P sc.n b E') ≤ betaScale2 * sc.e := by
    rw [hOptionElimEq, hBEqSmul]
    exact hYBound
  have hMismatchLeTauQuarter : prob (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [hVNoneEq, hVU]
    exact hVDisagreeLeQuarter
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := le_trans hOneLeT5 hTLeSq
  have hDivLambdaBound : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left hInvTPowNonneg
  have hInvTPowLeSum : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have hRBound2 : ∀ v, (D.R v : ℝ) ≤ betaScale2 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [hRadiusEq4 v]; linarith only [hActivityMulGNonneg, hPowNonneg8]
  have hDzBound : ∀ v, w.d.D (D.z v) ≤ betaScale2 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, hActivityMulGNonneg]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [hTauLower]
  have hTauQuarterNonneg : 0 ≤ sc.τ / 4 := by linarith only [hTauLower]
  have hActivityMulGLeSum : betaScale2 * sc.G ≤ betaScale2 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [hPowNonneg8, this]
  have hAB : betaScale2 * sc.G ≤ betaScale2 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right hPowNonneg8
  have hCoeffDiffBounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((hDiffSupport m μ hd).1.2).trans hHiLeBetaTSq, (hDiffSupport m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (hNLogPLeT P hP).trans hTLeSq
  have hMostGoodPrimes := PrimeWeights2.ForMostGoodPrimes.mono _ hMostPrimes3 hDivLambdaBound fun P _ hP => hP
  have hMostGoodPrimesAt := fun v => PrimeWeights2.ForMostGoodPrimes.mono _ (hCover18 v) hInvTPowLeSum fun P _ hP => hP
  have hMonoBound := Setup2.PathApproximation.mono w hyA hActivityMulGLeSum hAB le_rfl
  have hScaleBound := accumulated_scale_error_le_half hT (Nat.cast_nonneg _) hCountLeTPow hTPowLeLambda
  have hCardTauBound := eight_mul_tau_quarter_le_half hT (Nat.cast_nonneg _) hcard hTauLower sc.tLe sc.tPowInvPos sc.power_bound
  exact dist_truncated_average_le w hOneLeTSq hn2 j (hcard.trans hTLeSq) b hb hOneLeBetaTSq hBLeBetaTSq hsupp hPrimeCondition3 hBInterlacing hThreeLe7 hCoeffDiffBounds V hVLoc3 hExistsApproximation cN hCNInjective
    u₁ hcNNeU hLogCNLeTSq (hu₁.trans hTLeSq) hMostGoodPrimes D hDegEq6 hRBound2 hfin hDzBound hMostGoodPrimesAt hV₁ hMismatchLeTauQuarter hτ' hy0 hMonoBound hx hScaleBound hTauQuarterNonneg hCardTauBound hScaledSumBound

theorem integer_step_scale_bounds {T β betaScale2 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (hScaleNonneg6 : 0 ≤ betaScale2) (hScaleLeBetaTSq : betaScale2 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ betaScale2 * e ∧ betaScale2 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * betaScale2 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPowLeBeta : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ hOneLeT5 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ hOneLeT5
  have hBetaPos : 0 < β := by linarith
  have hTwelveLePowC : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
  refine ⟨by positivity, mul_nonneg hScaleNonneg6 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, hTPowLeBeta⟩
  · calc betaScale2 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul hScaleLeBetaTSq (he.trans (inv_anti₀ (by positivity) hTwelveLePowC)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))) hBetaPos.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * betaScale2 * T ^ 4)
    have h4 : betaScale2 * T ^ 4 ≤ β * T ^ 6 := by
      calc betaScale2 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right hScaleLeBetaTSq (by positivity)
        _ = β * T ^ 6 := by ring
    have h6 : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ hOneLeT5 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have hKPos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ hKPos (by positivity)]
    have hTwoLeTPow : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ hOneLeT5 (by norm_num))
    have hTPowSplit : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have hTFourthNonneg : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hTwoLeTPow (mul_nonneg hBetaPos.le hTFourthNonneg), mul_le_mul_of_nonneg_left hk hBetaPos.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ hOneLeT5 (by omega)) hβ

end ScaleArithmetic
end ZeroEstimates
