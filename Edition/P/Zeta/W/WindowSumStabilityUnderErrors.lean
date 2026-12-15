/- Reading edition
Bounds distances between iterated box sums by sums of coordinatewise distances, gives
union and collision bounds for event probabilities, and concludes that two encodings with
rare disagreement give nearby window sums.
-/

module

public import P.Zeta.K.KappaFoldGramLowerBound
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.F.FilterGridLiftsAndWindowWeights
public import P.Zeta.T.ThreeNodeGramAndInterpolationBounds
public import P.Zeta.N.NodeShellAndFramedSumBounds
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowStability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace EntropyEstimates

theorem dist_foldr_box_le_sum_dist2 {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_finset_box_sum_le_sum_dist5 {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (s : Finset σ) (u v : σ → X) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_le_sum_dist2 u v s.toList

theorem probability_mono3 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : AuxiliaryTheory.PrimeCoordinates.prob A ≤ AuxiliaryTheory.PrimeCoordinates.prob B := by
  unfold AuxiliaryTheory.PrimeCoordinates.prob
  exact measureReal_mono (fun o ho => h o ho)

theorem prob_or_le_add3 (A B : SampleDomain → Prop) :
    AuxiliaryTheory.PrimeCoordinates.prob (fun o => A o ∨ B o) ≤ AuxiliaryTheory.PrimeCoordinates.prob A + AuxiliaryTheory.PrimeCoordinates.prob B := by
  unfold AuxiliaryTheory.PrimeCoordinates.prob
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem isAdmissible_smul_indicator {r n : ℕ} {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    IsDecreasingTable n (t • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ZetaTheory.ThreeNodeInterpolation.smul_profile_apply]
  refine ZeroEstimates.Independence5.isDecreasingProfile_smul3 (ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp (measurable_const.indicator hMeasurable3) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem entropy_sub_le_of_prob_ne_le {l N : ℕ} [NeZero N] {Z₁ Z₂ : SampleDomain → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : AuxiliaryTheory.PrimeCoordinates.prob (fun o => Z₁ o ≠ Z₂ o) ≤ q) (hqLeHalf : q ≤ 1 / 2) :
    AuxiliaryTheory.PrimeCoordinates.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.pair2 h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := AuxiliaryTheory.PrimeCoordinates.entropy_le_fano_const hL 0
  have hp : AuxiliaryTheory.PrimeCoordinates.prob (fun o => Z₁ o - Z₂ o ≠ 0) = AuxiliaryTheory.PrimeCoordinates.prob (fun o => Z₁ o ≠ Z₂ o) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.prob_congr fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ AuxiliaryTheory.PrimeCoordinates.prob (fun o => Z₁ o ≠ Z₂ o) := AuxiliaryTheory.PrimeCoordinates.Locality.prob_nonneg _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hMulLogNNonneg : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have hMismatchEntropyLe : Real.binEntropy (AuxiliaryTheory.PrimeCoordinates.prob (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (ZeroEstimates.bin_entropy_le_three_mul_sqrt_of_le_half hp0 (hq.trans hqLeHalf)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add hMismatchEntropyLe (mul_le_mul_of_nonneg_right hq hMulLogNNonneg))

theorem prob_fibre_ne_le_mul {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : CoordIndex2 κ m → SampleDomain → ZMod N}
    (h₁ : ∀ α, AuxiliaryTheory.PrimeCoordinates.prob (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, AuxiliaryTheory.PrimeCoordinates.prob (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    AuxiliaryTheory.PrimeCoordinates.prob (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := probability_mono3 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          AuxiliaryTheory.PrimeCoordinates.prob (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      ZeroEstimates.measure_finset_exists_le_sum _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (prob_or_le_add3 _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end EntropyEstimates

theorem exists_const_dist_windowSum_le : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → PrimePowerApproximation.isAdmissible2 sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : CoordIndex2 κ m → SampleDomain → ℤ) (E₁ E₂ : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ m)), Bounds5 τ₁ E₁ V → Bounds5 τ₂ E₂ V →
      dist (ϖ⁻¹ • scaledWindowFibreSum (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • scaledWindowFibreSum (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          PrimePowerApproximation.lowDigitSum sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ hOneLeTheta hThetaLeT hFourK κ m _hm hmLeTheta hKappaLeTheta P h7 hmLogPBound ϖ hϖ 𝒥 hMeasurable3 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ hWithin hESecond
  obtain ⟨hTPowLower, -, -⟩ := hFourK
  have hHundredLeT : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTPowLower
  clear hTPowLower
  have hTPos : 0 < sc.T := by linarith
  have hThetaLeTReal : Θ ≤ sc.T := by simpa using hThetaLeT
  have hmLeT : (m : ℝ) ≤ sc.T := hmLeTheta.trans hThetaLeTReal
  have hKappaLeT : (κ : ℝ) ≤ sc.T := hKappaLeTheta.trans hThetaLeTReal
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hmLogPLeT : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := hmLogPBound.trans hrp
  have hInvTLeLowDigitSum : sc.T⁻¹ ≤ ZetaTheory.PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold ZetaTheory.PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hTPos
  have hTMulUEqOne : sc.T * u = 1 := mul_inv_cancel₀ hTPos.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, AuxiliaryTheory.PrimeCoordinates.prob (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (EntropyEstimates.prob_fibre_ne_le_mul hWithin.2 hESecond.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * hTMulUEqOne
  have hH : ∀ k : Fin κ,
      √(AuxiliaryTheory.PrimeCoordinates.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := ZetaTheory.NodeShellEquivariance.nondegenerate_slice P m hWithin.1 k
    have hU₂ := ZetaTheory.NodeShellEquivariance.nondegenerate_slice P m hESecond.1 k
    have hUPowLeU : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := EntropyEstimates.entropy_sub_le_of_prob_ne_le hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hmLogPLeT (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * hTMulUEqOne
    have hPow39Le : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have hPow77Le : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hCombinedBound := h1.trans (add_le_add le_rfl h2)
    have hDiffEntropyLe : AuxiliaryTheory.PrimeCoordinates.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine hCombinedBound.trans ?_
      linarith [s1, hPow39Le, hPow77Le, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt hDiffEntropyLe
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have hFilterWeightLeOne : ∀ v : Fin 3, ZetaTheory.Filter.complementWeight v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [ZetaTheory.Filter.complementWeight, ZetaTheory.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (ZetaTheory.Filter.complementWeight v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (hFilterWeightLeOne v))
  have hSmallTBound : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • descendingProfileFamily m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : ZeroEstimates.Cone.prefixProfile m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [ZeroEstimates.Cone.prefixProfile]
      split_ifs
      · exact hγ
      · simp
    rw [ZetaTheory.ThreeNodeInterpolation.smul_profile_apply]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • ZeroEstimates.Cone.prefixProfile m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * ZeroEstimates.Cone.prefixProfile m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have hFilterCardLeThree : ((ZetaTheory.Filter.nodeLevels (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (ZetaTheory.Filter.nodeLevels (P : ℕ)).card ≤ 3 := by
      classical
      unfold ZetaTheory.Filter.nodeLevels
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (scaledWindowFibreSum (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (scaledWindowFibreSum (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold scaledWindowFibreSum
    refine (Admissibility.dist_projective_op_le_sum2 _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (EntropyEstimates.dist_finset_box_sum_le_sum_dist5 _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (ZetaTheory.NodeShellEquivariance.dist_nodeShellPoint_le P h7 m (EntropyEstimates.isAdmissible_smul_indicator hMeasurable3 le_rfl _)
          (fun i μ _ => hSmallTBound _ (ht _) i μ) _ (ZetaTheory.NodeShellEquivariance.nondegenerate_slice P m hWithin.1 k)
          (ZetaTheory.NodeShellEquivariance.nondegenerate_slice P m hESecond.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hFilterCardLeThree hc
  have hVarpiNeZero : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have hCancelVarpi : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ hVarpiNeZero, one_mul]
  have hKappaMPowBound : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have hKappaMLeTSq : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul hKappaLeT hmLeT (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * hTMulUEqOne
  have hSixtyUPowLeHalf : 60 * u ^ 17 ≤ u / 2 := by
    have hUPowLeSq : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUPowLeSq hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := hCancelVarpi
    _ ≤ 60 * u ^ 17 := hKappaMPowBound
    _ ≤ u / 2 := hSixtyUPowLeHalf
    _ ≤ PrimePowerApproximation.lowDigitSum sc 4 / 2 := by linarith

end ZetaTheory.Filter.WindowStability
