/- Reading edition
Uses powers of two between bounds and a power-of-two divisor choice to show that halving a
profile approximant is close to an approximant of the profile reduced by one half.
-/

module
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.P.PrimeWindowBandApproximation
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.P.ParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.SaturationEstimates.RampProfileFacts

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem profile_bounds_of_monotone_comp_le_id {n m : ℕ} {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : IsDecreasingProfile m a) (hOneLeA3 : ∀ j μ, a j μ ≤ 1) (hon : g.IsBandConstant a) :
    IsDecreasingProfile m (fun j μ => f (a j μ)) ∧ IsDecreasingProfile n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.IsBandConstant (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : IsDecreasingProfile m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (hOneLeA3 j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem exists_pow_two_between2 {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem exists_divisor_pow_two {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, hXPowLower, hPowLeTwoX⟩ := exists_pow_two_between2 hX
  push_cast at h
  have hTwoXLeTwoXA : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast hXPowLower, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have hANonneg : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right hPowLeTwoX hANonneg
      _ ≤ 2 ^ e' := h

private theorem rpow_thousandth_le_quarter {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hTPos4 : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, hXDef⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hXDef]
  have hx0 : 0 ≤ x := hXDef ▸ Real.rpow_nonneg hTPos4 _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [hXDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4]
    norm_num
  have hFourLeX : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem halving_profile_approx (hRH2 : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g → GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      PrimePowerApproximation.isAdmissible2 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.VanishingWeights sc q' a) (J' : w.VanishingWeights sc q' fun m μ => a m μ - 1 / 2),
      ControlledApprox (cutOutInWeight (1 / 2) J.toRationalApproximantFamily.toStructuralData) J'.toRationalApproximantFamily.toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := by
  obtain ⟨cH, hH⟩ := ZetaTheory.PrimePowerApproximation.exists_exponent_cut_approx_residual
  obtain ⟨cG, hG⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hRH2
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hRH2 ce
  obtain ⟨cc, hcF, hCGCHLe, hTenLeCc⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hCGLeCc : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW hGAux hScaleOk he a m hm ha hOneLeA3 hon l L hLittleLLeL hExp hJoin q q' _ _ hQPrimeSpec3 hQSpec hLogQLt hLogQPrimeLt J J'
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 ≤ sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hW.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos4 hOneLeBeta
  have hYLower := seven_le_scale_y sc
  have hOneLeYPow : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := by linarith
  have hTwoPowLeYPow : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLogQPrimeNonneg : 0 ≤ Real.log q' := Real.log_nonneg hOneLeQAux
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hFirstBound := rpow_thousandth_le_quarter hScaleOk.1
  have hLogQLeTRoot : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQPrimeQuarter : Real.log q' ≤ sc.T / 4 := by linarith
  have hLogQLeT : Real.log q ≤ sc.T := by linarith
  have hLogQPrimeLeT : Real.log q' ≤ sc.T := by linarith
  have hQPrimeLower3 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul hTwoPowLeYPow (pow_le_pow_left₀ hTPos4 hTLeBetaT cc) (by positivity) hYPowNonneg
      _ ≤ q' := hLogQPrimeLt
  have hTPowTenLeQPrime : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ hOneLeT hTenLeCc
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := hQPrimeLower3
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT)
    linarith
  have hCastQQPrime : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have hQPrimeLeProd : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [hCastQQPrime]; exact le_mul_of_one_le_left (by linarith) hOneLeQ
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [hCastQQPrime]; exact mul_le_mul_of_nonneg_left hTPowTenLeQPrime (by linarith)
  have hLogQQPrimeBound : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hCastQQPrime, Real.log_mul (lt_of_lt_of_le one_pos hOneLeQ).ne' (lt_of_lt_of_le one_pos hOneLeQAux).ne']
    linarith
  have hLogProdLeT : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have hForAllBQ : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], IsDecreasingProfile sc.n b → g.IsBandConstant b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.VanishingWeights sc Q b) := by
    intro b Q _ hb hbt hb1 hQ hLogQ4
    exact hF w sc g (wide_scale_parameters_antitone hcF hW) ((pow_le_pow_right₀ hOneLeBetaT hcF).trans hGAux) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT hcF) hYPowNonneg).trans (hLogQPrimeLt.trans hQ)) hLogQ4
  have hEstimateAtM : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], IsDecreasingProfile m b → (∀ j μ, b j μ ≤ 1) →
      g.IsBandConstant b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : ZetaTheory.CellStableFamily w sc Q b, ZetaTheory.PrimePowerApproximation.CellApproximationBounds ζ := by
    intro b Q _ hb hb1 hbt hbw hQ hLogQ4
    exact hG w sc g hR ((pow_le_pow_right₀ hOneLeBetaT hCGLeCc).trans hGAux) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L hLittleLLeL (by exact_mod_cast hExp) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) hLogQ4
  have hAdmissibleAtN : IsDecreasingProfile sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨hWeightBase, hWeightScale, hWeightAdd, hWeightStep3, hWeightLast⟩ := profile_bounds_of_monotone_comp_le_id (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha hOneLeA3 hon
  obtain ⟨-, hScaleAux5, hAddAux, hStepAux8, -⟩ := profile_bounds_of_monotone_comp_le_id (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha hOneLeA3 hon
  have hHalfSumMinLe : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨hBaseRule, hScaleRule, hAddRule, hStepRule, hFinalRule⟩ := profile_bounds_of_monotone_comp_le_id (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) hHalfSumMinLe
    hm ha hOneLeA3 hon
  have hHalfSumEq : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hOneLeT)
  have hLargeQPrime : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ hOneLeT hCGCHLe
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have hTwiceTPowProdLe : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left hTwiceTPowProdLe (by positivity)
      _ ≤ q' := hQPrimeLower3
  obtain ⟨d, hDPos, hQAux, hDStep, hDBound⟩ := exists_divisor_pow_two hQPrimeSpec3 hX1 (one_le_pow₀ hOneLeT) hLargeQPrime
  have : NeZero d := ⟨hDPos.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have hdLeQPrime : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)) hDBound
  have hQPrimeCG : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := hDStep.trans hdLeQPrime
  have hLogDLeQuarterT : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast hDPos) hdLeQPrime).trans hLogQPrimeQuarter
  have hMinSupport : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i :=
    fun j μ h => hJoin j μ (hWeightLast j μ h)
  have hVanishingNonempty : Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [hHalfSumEq]
    exact hForAllBQ _ q hScaleRule hStepRule hAddRule hQPrimeLeQ hLogQLeT
  have hZetaExists : ∃ ζ : ZetaTheory.CellStableFamily w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      ZetaTheory.PrimePowerApproximation.CellApproximationBounds ζ := by
    rw [hHalfSumEq]
    exact hEstimateAtM _ q' hBaseRule hAddRule hStepRule (fun j μ h => hJoin j μ (hFinalRule j μ h)) hQPrimeCG hLogQPrimeQuarter
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) hScaleOk (by norm_num) hQAux hDBound
    hQSpec hLogQLeTRoot (hForAllBQ a q hAdmissibleAtN hon hOneLeA3 hQPrimeLeQ hLogQLeT) (hForAllBQ _ q hWeightScale hWeightStep3 hWeightAdd hQPrimeLeQ hLogQLeT)
    (hForAllBQ _ q hScaleAux5 hStepAux8 hAddAux hQPrimeLeQ hLogQLeT) (hEstimateAtM _ d hWeightBase hWeightAdd hWeightStep3 hMinSupport hDStep hLogDLeQuarterT)
    (Q₂ := q * q') hQ₂ hLogQQPrimeBound (hForAllBQ a (q * q') hAdmissibleAtN hon hOneLeA3 hQPrimeLeProd hLogProdLeT)
    (hForAllBQ _ (q * q') hWeightScale hWeightStep3 hWeightAdd hQPrimeLeProd hLogProdLeT) hVanishingNonempty hZetaExists
    (hForAllBQ _ q' hWeightScale hWeightStep3 hWeightAdd le_rfl hLogQPrimeLeT) J J'

end ZetaTheory.Full2.SaturationEstimates.RampProfileFacts
