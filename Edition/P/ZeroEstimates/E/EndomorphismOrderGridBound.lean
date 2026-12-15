/- Reading edition
Uses elementary scale-threshold arithmetic helpers to bound an averaged endomorphism-order
quantity for a support filtration at a prime below the scaling threshold by a quadratic
grid-scale product.
-/

module

public import P.ZeroEstimates.G.GradedSupportFiltrationEstimates
public import P.ZeroEstimates.S.ScaledProfilesAndModularApproximations
public import P.ZeroEstimates.Q.QuantitativeErrorBudgetInequalities
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.L.LargeParameterPowerAndErrorBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

private theorem nat_le_pow61_of_lt {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hkLt2 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPowSucc : T ^ 61 = T ^ 60 * T := by ring
  have hOneLeTPowSixty : 1 ≤ T ^ 60 := one_le_pow₀ hOneLeT5
  nlinarith

private theorem le_of_le_mul_one_sub_inv {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem mul_le_of_le_of_mul_le2 {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem one_lt_beta_mul_threshold {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem pow61_add_le_pow62 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ hOneLeT5 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ hOneLeT5
  nlinarith

private theorem two_hi_div_le {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hkPos2 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ hkPos2 (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ hOneLeT5 (by norm_num))
    nlinarith [pow_pos hTPos4 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos hTPos4 2
    nlinarith
  have hBetaProductEq : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem ceil_activity_bound {T β betaScale2 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hMatchNonneg : 0 ≤ betaScale2) (hMatchLe : betaScale2 ≤ β * T ^ 2) :
    ((⌈2 * betaScale2 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * betaScale2 * T ^ 4⌉₊ : ℝ) < 2 * betaScale2 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * betaScale2 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos hTPos4 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ hOneLeT5 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem hundred_le_beta_mul_sq {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem three_le_of_pow60_le {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ hOneLeT5 (by norm_num))) hk
  exact_mod_cast h3

theorem endomorphism_order_bound (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {supportedSet : ℕ} (hExpNonneg3 : 1 ≤ supportedSet)
    (hBalance6 : ScaleConditions2 (2000 * (supportedSet + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsDecreasingProfile sc.n (a α)) (hProfile2 : ∀ α, g.IsBandConstant (a α))
    (hOneLeA3 : ∀ α m μ, a α m μ ≤ 1) {betaScale2 lo hi : ℝ} (hBetaLe12 : g.β ≤ betaScale2) (hMatchLe : betaScale2 ≤ g.β * sc.T ^ 2)
    (hBetaLeLo : g.β ≤ lo) (hLoLeHi4 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hRatioLe10 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (hEval13 : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      betaScale2 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
    (X : SampleDomain → ZMod N) (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2)
    (hCardLe35 : (Fintype.card bound12 : ℝ) ≤ Real.exp sc.T) (hCardSecondLe : (Fintype.card indexType2 : ℝ) ≤ Real.exp sc.T)
    (hNondegData : Uniform2 (fun ω => (X ω, T₀ ω, T₁ ω)))
    {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgNumbers β)] (U : ∀ β, SampleDomain → ZMod (AlgNumbers β))
    (hU : ∀ β, Uniform2 (U β)) (hU₀ : ∀ a, determinedBy (U (.inl a)) T₀) (hU₁ : ∀ b, determinedBy (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (supportedSet + 100)) ≤ AlgNumbers β ∧ (AlgNumbers β : ℝ) ≤ Real.exp sc.T)
    (hEncodings : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω β => E β ω) ∧
      ∀ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (U β)) ω) ≤ sc.τ / 4)
    (hNLarge2 : (AlgNumbers (.inr j) : ℝ) * sc.T ^ (2000 * (supportedSet + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (hCRange : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (hLogCLe : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (hLogUlLe : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {errorEps : ℝ} (hEpsEq5 : errorEps = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (hMostPrimes3 : sc.ω.ForMostGoodPrimes errorEps fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : LocalModels.Data2 w.A.M k) (hGEq15 : ∀ v, D.g v = shear6 (c v)) (hREq3 : ∀ v, D.R v = ⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ supportedSet)
    (hCover18 : ∀ v, sc.ω.ForMostGoodPrimes errorEps fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Bounds5 (sc.τ / 4) E (fun α => α.elim (lift2 X) fun β => lift2 (U β)) →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P sc.n (betaScale2.toNNReal • a)
        (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {threshold4 : ℕ} (hThresholdEq : threshold4 = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    filtrationDefect q₀ D.supportFiltration v threshold4 ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have hApplyFull := hBalance6
  obtain ⟨⟨he, -⟩, -, hExp, hTPowLeBeta, hApplyFifth, hApplySixth, hApplySeventh, hThin, -⟩ := hBalance6
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith only [hT]
  have hExponentLowerBound : 100000 ≤ 2000 * (supportedSet + 100) := by omega
  have hTPowThousandLeBeta : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT5 (by omega)) hTPowLeBeta
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowLeBeta
  have hBetaPos : 0 < g.β := g.betaPos
  have hMatchNonneg : 0 < betaScale2 := lt_of_lt_of_le hBetaPos hBetaLe12
  have hLoPos : 0 < lo := lt_of_lt_of_le hBetaPos hBetaLeLo
  have hTPowSixtyLeK : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hkLt2 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hKLeTPowSixtyOne : (k : ℝ) ≤ sc.T ^ 61 := nat_le_pow61_of_lt hT hkLt2
  have hThreeLeK : 3 ≤ k := three_le_of_pow60_le hT hTPowSixtyLeK
  have hKPos : 0 < k := by omega
  have hQZeroRealPos : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have hHiDivLoNonneg : 0 ≤ hi / lo := div_nonneg (by linarith) hLoPos.le
  have hHiDivLoLeT : hi / lo ≤ sc.T := (le_of_le_mul_one_sub_inv hTPos4 hQZeroRealPos.le hRatioLe10).trans hq₀
  have hInrJRealPos : (0 : ℝ) < AlgNumbers (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hSumBound := ApproximationBounds5.tau_error_le_inv_pow (T := sc.T) (e := sc.e) (τ := sc.τ) (AlgNumbers := AlgNumbers (.inr j)) (degreeVec := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT hExponentLowerBound sc.tPowInvPos he sc.tauBound2 (by positivity) hKLeTPowSixtyOne hQZeroRealPos.le hq₀ hInrJRealPos hNLarge2
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hTermNonneg : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgNumbers (.inr j) / N := by positivity
  have hTauQuarterNonneg : 0 ≤ sc.τ / 4 := by have := sc.tauPos; positivity
  have hTauLeErr : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [hSumBound, hTermNonneg]
  have hTermLe : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgNumbers (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [hSumBound, hTauQuarterNonneg]
  obtain ⟨hFirst, hCardErrLeHalf⟩ := ApproximationBounds5.aux_bound_and_card_small (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT hTPowThousandLeBeta hKLeTPowSixtyOne
    hcard (by positivity) le_rfl
  have hLoLeP : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.bounded2 P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hSevenLeP : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
    have hLogCoeffBound : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [hSevenLeP]) (sc.bounded2 P hP).2
    have hnNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact mul_le_of_le_of_mul_le2 hnNonneg hLogCoeffBound sc.depthBound2
  have hOneLtBetaT : 1 < g.β * sc.T := one_lt_beta_mul_threshold hOneLeBeta hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExp hBetaPos.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (supportedSet + 100)) := pow_lt_pow_right₀ hOneLtBetaT (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, hApplyFifth]
  have hTPowLeBetaTPow : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (supportedSet + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (supportedSet + 100)) := pow_le_pow_right₀ hOneLeT5 (by omega)
    have h2 : sc.T ^ (2000 * (supportedSet + 100)) ≤ (g.β * sc.T) ^ (2000 * (supportedSet + 100)) :=
      pow_le_pow_left₀ hTPos4.le (le_mul_of_one_le_left hTPos4.le hOneLeBeta) _
    linarith only [h1, h2]
  have hSumLtP : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← hApplySeventh]
      push_cast
      have hTPowSumLe : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := pow61_add_le_pow62 hT
      linarith only [hKLeTPowSixtyOne, hq₀, hTPowSumLe, hTPowLeBetaTPow, hApplyFifth]
    have h1 := (hThin P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ := fun α => α.elim (lift2 X) fun β => lift2 (U β) with hVDef
  have hXNondeg : Uniform2 X := (nondegenerate_pair_iff.mp hNondegData).1
  have hIndepXPair : Indep X (pair2 T₀ T₁) := (nondegenerate_pair_iff.mp hNondegData).2.2
  have hVLoc : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp hXNondeg.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (AlgNumbers β) => ((z.val : ℕ) : ℤ))
  have hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, determinedBy (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have hWrapProb : ∀ v : ZMod (q₀ : ℕ), prob (fun ω => lift2 (shift2 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      lift2 X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      hIndepXPair.mono (Locality.factors_through_self X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgNumbers (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have hUValLe : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ AlgNumbers (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hUlNonneg : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have hUlLe : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg hUlNonneg, abs_of_nonneg (by positivity)]
      exact mul_le_mul hUlLe hUValLe (by positivity) (by positivity)
    exact (AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hXNondeg hind hm).trans hTermLe
  have hcNeUl : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (hCRange w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ errorEps := by
    rw [hEpsEq5]
    have := sc.ω.lambda_pos2
    positivity
  have hv' : ∀ v, sc.ω.ForMostGoodPrimes errorEps fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold PrimeWeights2.ForMostGoodPrimes
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨hLeft, h1b⟩ := hCRange w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have hPBound := hSumLtP P hP.1
    omega
  obtain ⟨hUniform, hScaledBound, hTailBound⟩ := scaled_profile_decreasing_bounded_supp (g := g) (n := sc.n) ha hProfile2 hOneLeA3 hMatchNonneg.le hOneLeBeta hK'
  have hScaledLe2 : ∀ α m μ, ((betaScale2.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (hScaledBound α m μ).trans hMatchLe
  have hHiDivKLe : 2 * hi / k ≤ g.β / sc.T ^ 2 := two_hi_div_le hT hBetaPos hhi hTPowSixtyLeK
  obtain ⟨hint', hMidBound, -⟩ := scaled_profile_gap_bounds (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (scaleUpper := g.β * sc.T ^ 2) (k := k) hMatchNonneg hhi hKPos hHiDivKLe hint hEval13
  have hR₀ : ((⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := ceil_activity_bound hT hOneLeBeta hMatchNonneg.le hMatchLe
  have hParamBound := ApproximationBounds5.parameter_constraints_bundle (c' := supportedSet) (c := 2000 * (supportedSet + 100)) (R₀ := ⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) hExpNonneg3 hTPowLeBeta sc.tPowInvPos he sc.threshold_le_half sc.lambdaLe hApplySixth hMatchNonneg.le hMatchLe hKLeTPowSixtyOne hR₀
  have hε : ((k : ℝ) + 2) * errorEps ≤ 1 / 2 := by rw [hEpsEq5]; exact hParamBound.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [hREq3 v]
    exact le_add_of_nonneg_left (by positivity)
  have hScaledSqLeR : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hScaleLarge : 100 ≤ g.β * sc.T ^ 2 := hundred_le_beta_mul_sq hT hOneLeBeta
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT5
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hBetaPos.le
  have hExistsApproximation := exists_approximation_with_bounds (c := 2000 * (supportedSet + 100)) (by omega) hApplyFull j hNondegData hU₀ hU₁ hQb hEncodings hNLarge2
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hThetaLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos4]; exact hOneLeT5
  have hApplyBound := finite_order_le_shear_error (w := w) (j := j) (b := betaScale2.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (scaleUpper := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (supportUpper := sc.lo)
    (τ := sc.τ / 4) (gatherBound := (sc.T ^ 900)⁻¹) (ε := errorEps) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ supportedSet)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := hUniform) (hScaleLarge := hScaleLarge) (hLowerBound17 := hScaledLe2) (he₁ := he₁)
    (hScaledSqLeR := hScaledSqLeR) (hsupp := hTailBound) (hPrimeCondition3 := hLoLeP) (hint := hint') (hk := hThreeLeK) (hEval13 := hMidBound)
    (hlo := hOneLeBeta.trans hBetaLeLo) (hlh := hLoLeHi4) (hhi := hhi) (hV := hVLoc) (hExistsApproximation := hExistsApproximation) (hτ := hTauQuarterNonneg)
    (hTauLeErr := hTauLeErr) (hCardErrLeHalf := hCardErrLeHalf) (hc := hc) (hLogCoeffBound := hLogCLe) (hMostPrimes3 := hMostPrimes3) (hg := hGEq15) (hR := hR)
    (hfin := hfin) (hD := hD) (hCover18 := hCover18) (hε := hε) (hΛ := hParamBound.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (hNondegData := hNondegData) (hN := hN) (hCardLe35 := hCardLe35) (hCardSecondLe := hCardSecondLe) (hVNoneEq := rfl) (hVLeft := hVLeft) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (hLogUlBound := hLogUlLe) (hcNeUl := hcNeUl) (hv' := hv') (hWrapProb := hWrapProb)
    (θ := 1 / sc.T) (hθ := hθ) (hThetaLeOne := hThetaLeOne) (hRatioLe10 := hRatioLe10)
    (q := max threshold4 (2 * shearGridSize (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have hModBound := monotone_integratedDefect q₀ D.supportFiltration v (le_max_left threshold4 (2 * shearGridSize (g.β * sc.T ^ 2) sc.T))
  refine le_trans hModBound (le_trans hApplyBound ?_)
  rcases le_or_gt 0 (shearErrorBudget (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact scaled_error_le_beta_sq_T_pow hT hHiDivLoNonneg hHiDivLoLeT h0 hFirst
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * shearErrorBudget (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end ZeroEstimates
