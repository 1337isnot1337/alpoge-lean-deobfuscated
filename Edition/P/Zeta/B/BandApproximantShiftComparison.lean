/- Reading edition
Uses band approximants and tower sandwich bounds to control the squared distance between
two shifted evaluations by 100 divided by √T.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.D.DigitDecompositionCellDistance
public import P.Zeta.M.MeanZeroPartitionBracketLemmas
public import P.ZeroEstimates.W.WeightPairingNormEstimates
import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BandShiftComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

private theorem harmonic_balance_antitone {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScaleConditions2 c' sc g) : ScaleConditions2 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, hKEtaLeOne2, hTPowLeBeta, hBetaLeLo, hScaleBound, hlo, hThin, hY⟩ := h
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hPowLe26 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT5 hcc
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowLeBeta
    nlinarith
  have hBetaTPowMono : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos hPowLe26), hτ⟩, hK, hKEtaLeOne2, le_trans hPowLe26 hTPowLeBeta, le_trans hBetaTPowMono hBetaLeLo,
    le_trans hBetaTPowMono hScaleBound, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := hThin P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos hPowLe26
  nlinarith

private theorem quadratic_error_le_hundred_div {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem linear_error_le_hundred_div {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem le_two_sqrt_of_sq_le_eight_mul {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem shifted_partition_dist_sq_bound (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.IsBandConstant a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.VanishingWeights sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.VanishingWeights sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : CellStableFamily w sc q' a,
      (∀ X : SampleDomain → ZMod q', Uniform2 X → |norm2 (ζ'.Y X) ^ 2 - crossEnergy sc.n a a| ≤ 1 / sc.T) →
    ∀ (degreeVec : ℕ) [NeZero degreeVec], (∀ P ∈ sc.ω.S, Nat.Coprime degreeVec P) →
      (degreeVec : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : SampleDomain → ZMod q) (E : SampleDomain → ZMod degreeVec) (X' : SampleDomain → ZMod q'), Uniform2 (fun o => (X₁ o, E o, X' o)) →
      |pairing2 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q))
               (partitionValue w.A.toEquivariantModel (pair2 X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • partitionValue w.A.toEquivariantModel (pair2 X₁ E))
          (ζ'.Y X' ⊞₂ ρ • partitionValue w.A.toEquivariantModel (pair2 X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := ZetaTheory.SelectedCoordinatePairs.dist_cell_digit_decomposition_le hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z hMid a ht q _ hqz J M hM hMz hStep q' _ hq' ζ' hζ' degreeVec _ hNatCast hQBound X₁ E X' hU
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hMid.width_params_exist.2.2.2.1
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT5
  have hOneLeBetaT2 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hHundredLeS : (100 : ℝ) ≤ S := le_trans hMid.logBound2 hMid.valLeOne
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hMid.hSPowLeT3
  have hZLeTDivHundred : z ≤ sc.T / 100 := by nlinarith [hMid.valLeOne]
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hOneLeSizeCast : (1 : ℝ) ≤ degreeVec := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne degreeVec)
  have hPowLe26 : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT2 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ hOneLeBetaT2 (by omega)
  have hOneLeBetaTPow : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ hOneLeBetaT2
  have hSizeCastLeQ : (degreeVec : ℝ) ≤ q := by
    have h1 : (degreeVec : ℝ) ≤ degreeVec * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le hOneLeQAux (one_le_pow₀ hOneLeBetaT2)
      nlinarith
    linarith
  have hQLe9 : degreeVec ≤ q := by exact_mod_cast hSizeCastLeQ
  have hOneLeM : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le hOneLeQ hOneLeBetaTPow) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at hOneLeM; norm_num at hOneLeM⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hQPos4 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeSize : 1 ≤ degreeVec := Nat.one_le_iff_ne_zero.mpr (NeZero.ne degreeVec)
  have weightsAtM : w.VanishingWeights sc M a := (hStep M le_rfl (Nat.le_mul_of_pos_right M hQPos4)).some
  have weightsAtSizeMulM : w.VanishingWeights sc (degreeVec * M) a :=
    (hStep (degreeVec * M) (Nat.le_mul_of_pos_left M hOneLeSize) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M hQLe9)).some
  have hLogSizeMulMLe : Real.log ((degreeVec * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) hSizeCastLeQ
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.schemeTensor i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have hKEtaLeOne2 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [hMid.scaled_bound_le]
  have hExpKEtaLe : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := hMid.scaled_bound_le
    push_cast
    linarith
  have hd := hcd w sc g (harmonic_balance_antitone (by omega) hMid.width_params_exist) (hPowLe26.trans hMid.scaleCondition) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using hExpKEtaLe) a sc.n le_rfl J.toBoundedStep J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' degreeVec hNatCast q
    (by
      have h0 : (0 : ℝ) ≤ degreeVec * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (hPowLe26.trans hpow2) h0) hQBound)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left hPowLe26 h0) hM)
    hLogSizeMulMLe weightsAtM weightsAtSizeMulM J X₁ E X' hU
  have hNestedPairNondeg : Uniform2 (pair2 X₁ (pair2 E X')) := hU
  have hU' : Uniform2 (pair2 (pair2 X₁ E) X') := Locality.nondegenerate_comp_equiv hNestedPairNondeg (Equiv.prodAssoc _ _ _).symm
  obtain ⟨hPairNondeg, hX', hind⟩ := nondegenerate_pair_iff.mp hU'
  obtain ⟨hX₁, -, hIndepXE⟩ := nondegenerate_pair_iff.mp hNestedPairNondeg
  have hSumNondeg : Uniform2 fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.shearMatrix hX₁ hIndepXE fun v : ZMod degreeVec × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((degreeVec * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [pair2, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)).mean2 = 0 := J.mean _ hSumNondeg
  have hMeanZero : (ζ'.Y X').mean2 = 0 := ζ'.mean _ hX'
  have hfix : Invariant2 X' (ζ'.Y X') := ζ'.fix _ hX'
  have hPairEntropyLe : H (pair2 X₁ E) ≤ 2 * sc.T := by
    rw [hPairNondeg.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) hSizeCastLeQ
    linarith
  have hScaledErrorLeInvT : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have hErrorLeInvTPow : sc.e ≤ (sc.T ^ c)⁻¹ := hMid.width_params_exist.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
    have hInvTPowLeInvCube : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (hErrorLeInvTPow.trans hInvTPowLeInvCube) hTPos.le
    have hScaledInvCubeLe : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) hTPos]
      nlinarith
    nlinarith
  have hg : crossEnergy sc.n a a ≤ z := by
    have h1 := selfPairing_le (n := sc.n) ht J.le_one J.toBoundedStep.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul hMid.scaled_linear_term_le_fourth_pow hKEtaLeOne2 (by have := g.etaPos; positivity) (by linarith [hMid.logBound2])
    linarith
  have hWeightBounds := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hSumNondeg)
  have hZetaBounds := abs_le.mp (hζ' X' hX')
  have hInvTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT5
  have hna : norm2 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := le_two_sqrt_of_sq_le_eight_mul (normOf_nonneg _) (by linarith [hWeightBounds.1, hWeightBounds.2, hZetaBounds.1, hZetaBounds.2])
  have hnx : norm2 (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := le_two_sqrt_of_sq_le_eight_mul (normOf_nonneg _) (by linarith [hWeightBounds.1, hWeightBounds.2, hZetaBounds.1, hZetaBounds.2])
  have hn : |norm2 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      norm2 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have hTwoDivTSplit : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hTwoDivTSplit]; constructor <;> linarith [hWeightBounds.1, hWeightBounds.2, hZetaBounds.1, hZetaBounds.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have hTenLeS : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hTEqSSq : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt hTPos.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have hTwiceTLeSq : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← hTEqSSq]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt hTwiceTLeSq
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := ZetaTheory.SelectedCoordinatePairs.HasUniformPathApproximation.abs_gram_partition_le w.A hPairNondeg.1 hX'.1 hind.symm ha hMeanZero hfix hPairEntropyLe hna hnx hd hn
    exact h.trans (quadratic_error_le_hundred_div hTenLeS hTEqSSq hr)
  · have h := ZetaTheory.SelectedCoordinatePairs.HasUniformPathApproximation.dist_add_smul_partition_sq_le w.A hPairNondeg.1 hX'.1 hind.symm ha hMeanZero hfix hPairEntropyLe hna hnx hd hn hρ
    exact h.trans (linear_error_le_hundred_div hTenLeS hTEqSSq hr)

end ZetaTheory.BandShiftComparison
