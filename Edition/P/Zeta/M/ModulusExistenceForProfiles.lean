/- Reading edition
Proves zero and grid profiles satisfy decreasing and band constant conditions, gives
integer approximation lemmas, and constructs moduli with vanishing weights for grid,
suffix, prefix and auxiliary profiles.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.S.ShiftedGridProfileDecreasingBounds
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates
public import P.ZeroEstimates.G.GridGlueAndEntropyErrorEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ModulusExistence
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2 ZetaTheory.Full2.ShiftedGridProfiles

theorem isDecreasingProfile_zero3 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem isBandConstant_zero2 (g : ExtendedGridPoint) : g.IsBandConstant (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem isBandConstant_gridProfile2 (g : ExtendedGridPoint) (f : ℕ → ℕ) : g.IsBandConstant (bandIndicatorProfile2 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold bandIndicatorProfile2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (ZeroEstimates.ScaleLemmas2.cell_index_eq_of_mem g h hμ)),
          Set.indicator_of_notMem (fun h => hi (ZeroEstimates.ScaleLemmas2.cell_index_eq_of_mem g h hμ'))]
    · rfl
  · unfold bandIndicatorProfile2
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem ite_zero_gridProfile_props (g : ExtendedGridPoint) (f : ℕ → ℕ) {n : ℕ} (hFLe6 : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    IsDecreasingProfile n (if p then (0 : ℕ → ℝ → ℝ≥0) else bandIndicatorProfile2 g f) ∧
      g.IsBandConstant (if p then (0 : ℕ → ℝ → ℝ≥0) else bandIndicatorProfile2 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else bandIndicatorProfile2 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨isDecreasingProfile_zero3 n, isBandConstant_zero2 g, fun _ _ => by simp⟩
  · exact ⟨isDecreasingProfile_bandIndicator g hFLe6, isBandConstant_gridProfile2 g f, grid_indicator_le_one g f⟩

theorem mul_three_le_mul_three {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem exists_nat_between_pow {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have hEPowLower : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem log_nat_le_of_le_exp_pow {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem three_pow_mul_succ_le_exp_cube {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have h6 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hTwoCubeLeExpCube : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at hTwoCubeLeExpCube
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) h6 r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem exists_parameters_with_log_bounds (hRH2 : ZeroEstimates.BandApproximantExists) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), g.β⁻¹ ≤ sc.τ → GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    PrimePowerApproximation.isAdmissible2 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.VanishingWeights sc q (bandIndicatorProfile2 g f)) ∧
      Nonempty (∀ α, w.VanishingWeights sc Q (suffixGridProfile g f r k α)) ∧
      Nonempty (∀ α, w.VanishingWeights sc Q (prefixGridProfile g f r (r - k) α)) ∧
      Nonempty (∀ α, w.VanishingWeights sc q₀ (normalizedShiftedProfile r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hRH2 ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g hInvBetaLeTau hW hG hCore5 he Θ r k hr hk hrLe hrAux hΘ hThetaPow hNormY hLogBetaTLeTheta f hf
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTauPos : 0 < sc.τ := sc.tauPos
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr hTauPos.le
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hW.2.2.1
  have hBetaPos : 0 < g.β := g.betaPos
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, hEEqExpTheta⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [hEEqExpTheta]; exact Real.add_one_le_exp Θ
  have hTwoLeE : (2 : ℝ) ≤ E := by linarith
  have hOneLeE : (1 : ℝ) ≤ E := by linarith
  have hENonneg : (0 : ℝ) ≤ E := by linarith
  have hEPowMono : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ hOneLeE h
  have hEPowLower : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ hOneLeE
  have hBetaTLeE : g.β * sc.T ≤ E := by rw [hEEqExpTheta]; exact (Real.log_le_iff_le_exp hB0).mp hLogBetaTLeTheta
  have hTLeE : sc.T ≤ E := by nlinarith
  have hInvTauLeE : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ hTauPos hBetaPos).mpr hInvBetaLeTau).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [hEEqExpTheta]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact hNormY
  have hTPowTenLeEPowTen : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ hTPos.le hTLeE 10
  have hTPowNonneg : 0 ≤ sc.T ^ 10 := pow_nonneg hTPos.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := three_pow_mul_succ_le_exp_cube hrAux hEEqExpTheta
  have hThreePowMulSuccNonneg : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le hBetaTLeE cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 hENonneg)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (hEPowLower 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) hENonneg]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hTPos.le) hτi
      _ ≤ (E * E) * E * E := mul_three_le_mul_three (mul_nonneg hENonneg hENonneg) hTPos.le hτi le_rfl hTLeE hInvTauLeE
      _ = E ^ 4 := by ring
  obtain ⟨q', hqPrimePos, hqPrimeLower, hqPrimeUpper⟩ := exists_nat_between_pow (le_max_right _ _) hTwoLeE hx1
  have hqPrimeNonneg : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) hqPrimeLower
    rw [div_le_iff₀ hTauPos] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (hEPowMono _ _ (by omega)))) (hEPowLower _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := mul_three_le_mul_three hqPrimeNonneg hThreePowMulSuccNonneg hTPowNonneg hqPrimeUpper hD hTPowTenLeEPowTen
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := hEPowMono _ _ (by omega)
  obtain ⟨q, hqPos, hqLower, hqUpper⟩ := exists_nat_between_pow (le_max_right _ _) hTwoLeE hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hqLower
  have hYBetaPowLeq : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hqLower
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (hEPowLower _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul hqPrimeUpper hTPowTenLeEPowTen hTPowNonneg (pow_nonneg hENonneg _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', hQPrimePos, hMaxLeQ, hQPrimeGood⟩ := exists_nat_between_pow (le_max_right _ _) hTwoLeE hx3
  have hBigQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) hMaxLeQ
  have hNestedMaxBound : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (hEPowMono _ _ (by omega)))) (hEPowLower _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul hqUpper hTPowTenLeEPowTen hTPowNonneg (pow_nonneg hENonneg _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := mul_three_le_mul_three hBigQNonneg hThreePowMulSuccNonneg hTPowNonneg hQPrimeGood hD hTPowTenLeEPowTen
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := hEPowMono _ _ (by omega)
  obtain ⟨Q, hQPos, hQx, hQUpper⟩ := exists_nat_between_pow (le_max_right _ _) hTwoLeE hNestedMaxBound
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have hYBetaPowLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have hMaxLeEPow : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (hEPowMono _ _ (by omega)))) (hEPowLower _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := mul_three_le_mul_three hBigQNonneg hTPos.le hτi hQPrimeGood hTLeE hInvTauLeE
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := hEPowMono _ _ (by omega)
  obtain ⟨q₀, hqZeroPos, hqZeroLower, hq0Good⟩ := exists_nat_between_pow (le_max_right _ _) hTwoLeE hMaxLeEPow
  have h6 : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hqZeroLower
    rw [div_le_iff₀ hTauPos] at h
    linarith
  have hq0Large : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hqZeroLower
  have hLogqPrimeLe : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_nat_le_of_le_exp_pow hEEqExpTheta hqPrimePos (hqPrimeUpper.trans (hEPowMono _ _ (by omega)))
  have hLogqLe : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_nat_le_of_le_exp_pow hEEqExpTheta hqPos (hqUpper.trans (hEPowMono _ _ (by omega)))
  have hLogQPrimeLe : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_nat_le_of_le_exp_pow hEEqExpTheta hQPrimePos (hQPrimeGood.trans (hEPowMono _ _ (by omega)))
  have hLogQLe : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_nat_le_of_le_exp_pow hEEqExpTheta hQPos (hQUpper.trans (hEPowMono _ _ (by omega)))
  have hLogqZeroLe : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_nat_le_of_le_exp_pow hEEqExpTheta hqZeroPos (hq0Good.trans (hEPowMono _ _ (by omega)))
  have hMulThetaLeT : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := hThetaPow
  have hFieldAtT : GridParameters cF sc g sc.T := ZeroEstimates.WideScale.wide_scale_parameters_antitone hW (by omega)
  have hBetaTPowLeG : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have hForallWeights : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], IsDecreasingProfile sc.n b → g.IsBandConstant b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.VanishingWeights sc m b) :=
    fun b m _ hb hWeightProperty hle hm hl => hF w sc g hFieldAtT hBetaTPowLeG he hInvBetaLeTau b m hb hWeightProperty hle hm (hl.trans hMulThetaLeT)
  haveI : NeZero q := ⟨hqPos.ne'⟩
  haveI : NeZero Q := ⟨hQPos.ne'⟩
  haveI : NeZero q₀ := ⟨hqZeroPos.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨hqPrimePos.ne'⟩, inferInstance, ⟨hQPrimePos.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, h6, hLogqPrimeLe, hLogqLe, hLogQPrimeLe, hLogQLe, hLogqZeroLe,
    hForallWeights _ q (isDecreasingProfile_bandIndicator g hf) (isBandConstant_gridProfile2 g f) (grid_indicator_le_one g f) hYBetaPowLeq hLogqLe, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := ite_zero_gridProfile_props g f hf ((α.2 : ℕ) < k)
    exact hForallWeights (suffixGridProfile g f r k α) Q hs ho hl hYBetaPowLeQ hLogQLe
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := ite_zero_gridProfile_props g f hf (r - k < (α.2 : ℕ))
    exact hForallWeights (prefixGridProfile g f r (r - k) α) Q hs ho hl hYBetaPowLeQ hLogQLe
  · exact ⟨fun α => Classical.choice (hForallWeights (normalizedShiftedProfile r k g f α) q₀ (isDecreasingProfile_normalizedShifted k g hf α)
      (isBandConstant_normalizedShifted r k g f α) (normalizedShiftedProfile_le_one hr hk g f α) hq0Large hLogqZeroLe)⟩

end ZetaTheory.Full2.ModulusExistence
