/- Reading edition
Combines a sum estimate for path approximations, numeric error inequalities and threshold
monotonicity to show two families compatible with close prime-level models are globally
close under the carry action.
-/

module

public import P.Zeta.C.CellIndicatorProfiles
import P.Zeta.C.CoupledModularReduction
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem pathApprox_add_bounds (ω : PrimeWeights2) {a b : w.A.M.F} {S R B o : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hB : B ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (ha : w.PathApproximation a R B o) (hb : w.PathApproximation b R B o) :
    w.PathApproximation (a ⊞₂ b) (R + R + 1 / S) (B + B + 10 ^ 4 * (R + R + 1) * Real.log S) (2 * o + 1 / S) ∧
      ω.ForMostGoodPrimes (1 / S) fun P => dist (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b) ≤ 4 * o + 2 / S := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, hv, hvb⟩ := hb
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, hz, hZAux, hZBound⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS le_rfl hδ1 hR hR hB hB hΛ hu hv
  have hAddDistLe : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (dist_box_eq_of_compatible u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / S := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, PrimeWeights2.ForMostGoodPrimes.mono ω hZBound le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P z) ≤ 2 * o + 1 / S := by
    rw [dist_comm]; exact (w.reduceFiltration_dist_le P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.restrictValue P u ⊞₂ w.A.restrictValue P v) (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b) ≤ o + o :=
    (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ((w.reduceFiltration_dist_le P u a).trans hua) ((w.reduceFiltration_dist_le P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P z) (w.A.restrictValue P u ⊞₂ w.A.restrictValue P v)
    (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b)
  have e2 : 2 / S = 2 * (1 / S) := by ring
  linarith [hP.1]

private theorem sum_error_lt_one {G Λ ε B : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 1000 ≤ Λ) (hε : ε ≤ 1 / 10)
    (hB : B ≤ 3 * G ^ 30) :
    1 / 4 + ε + ε + ε + 1 / G ^ 30 + 1 / G ^ 30 +
      (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) < 1 := by
  have hGPos5 : 0 < G := by linarith
  have hOneLeG4 : 1 ≤ G := by linarith
  have hTenThousandLeGSq : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hFourThousandLeGPow : (4000 : ℝ) ≤ G ^ 19 :=
    le_trans (by linarith) (hTenThousandLeGSq.trans (pow_le_pow_right₀ hOneLeG4 (by norm_num)))
  have hScaledGElevenLeThirty : 4000 * G ^ 11 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 11 * G ^ 19 := by ring
    rw [this]
    nlinarith [pow_pos hGPos5 11]
  have e1 : 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) = 4000 * G ^ 11 := by
    rw [one_div, div_inv_eq_mul]
    ring
  have hnum : B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) ≤ 7 * G ^ 30 := by
    rw [e1]
    linarith
  have hScaledGPowLeThousand : 5600 * G ^ 37 ≤ G ^ 1000 := by
    have h2 : (5600 : ℝ) ≤ G ^ 963 :=
      le_trans (by linarith) (hTenThousandLeGSq.trans (pow_le_pow_right₀ hOneLeG4 (by norm_num)))
    have : G ^ 1000 = G ^ 37 * G ^ 963 := by ring
    rw [this]
    nlinarith [pow_pos hGPos5 37]
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 7) * Λ := by positivity
  have hRatioLeHundredth : (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have h1 : 1 / 100 * (1 / (8 * G ^ 7) * Λ) = Λ / (800 * G ^ 7) := by ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 7 * G ^ 30 * (800 * G ^ 7) = 5600 * G ^ 37 := by ring
    linarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 800 * G ^ 7)]
  have hInvGThirtyLeHundredth : 1 / G ^ 30 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hTenThousandLeGSq.trans (pow_le_pow_right₀ hOneLeG4 (by norm_num) : G ^ 2 ≤ G ^ 30)]
  linarith

private theorem small_error_le_cube_root {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (hTLeG : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have htPos : 0 < t := Real.rpow_pos_of_pos hTPos _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ hTPos hTLeG
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 htPos.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem compat_mono_threshold {τ₁ τ₂ e : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : HasPrimewiseApproximation sc τ₁ y yp e) (hτ : τ₂ ≤ τ₁) : HasPrimewiseApproximation sc τ₂ y yp e := by
  intro X hX
  exact PrimeWeights2.ForMostGoodPrimes.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hAlphaBound => hP E hE fun α => (hAlphaBound α).trans hτ

theorem le_of_compatible_prime_models (hT : PrimePowerApproximation.isAdmissible2 sc) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardLe33 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQLe11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΛ : sc.G ^ 1000 ≤ sc.ω.Λ)
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (hoNonneg2 : 0 ≤ o) (ho : o ≤ 1) (hCertificate : TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 4) (sc.G ^ 30) o)
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 4) (sc.G ^ 30) o)
    {xiLocal yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiEqv : ∀ P, Eqv (xiLocal P)) (hYpEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiLocal ε) (hy : HasPrimewiseApproximation sc τ' y yp ε)
    (hD : sc.ω.ForMostGoodPrimes (1 / 4) fun P => ApproxLe δ (xiLocal P) (yp P)) :
    Le liftAdd ξ y (δ + 4 * ε + 20 * o + PrimePowerApproximation.lowDigitSum sc 1) := by
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hGPos5 : 0 < sc.G := by linarith
  have hOneLeG4 : (1 : ℝ) ≤ sc.G := by linarith
  have hTrillionLeT : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hS : (100 : ℝ) ≤ sc.G ^ 30 := hG.trans (le_self_pow₀ hOneLeG4 (by norm_num))
  have hGThirtyPowTenLeLambda : (sc.G ^ 30) ^ 10 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hOneLeG4 (by norm_num)) hΛ
  have hGFourLeGThirty : sc.G ^ 4 ≤ sc.G ^ 30 := pow_le_pow_right₀ hOneLeG4 (by norm_num)
  have hτ1 : τ' ≤ 1 := by
    refine hTauLe5.trans (le_trans sc.tauBound2 (pow_le_one₀ (div_nonneg sc.tPowInvPos.le (by linarith [sc.hundred_le_T])) ?_))
    rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T]
  have hB₂ : sc.G ^ 30 + sc.G ^ 30 + 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
      3 * sc.G ^ 30 := by
    have hLogGThirtyLe : Real.log (sc.G ^ 30) ≤ 30 * sc.G := by
      rw [Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos hGPos5
      linarith
    have hLogGThirtyNonneg : 0 ≤ Real.log (sc.G ^ 30) := Real.log_nonneg (one_le_pow₀ hOneLeG4)
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG4
    have hA : 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
        10 ^ 4 * (3 * sc.G ^ 4) * (30 * sc.G) :=
      mul_le_mul (by linarith) hLogGThirtyLe hLogGThirtyNonneg (by positivity)
    have h3 : (100 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    have hConstLeGTwentyFive : (9 * 10 ^ 5 : ℝ) ≤ sc.G ^ 25 :=
      le_trans (by linarith [h3]) (pow_le_pow_right₀ hOneLeG4 (by norm_num : 3 ≤ 25))
    have hScaledGFiveLeThirty : 9 * 10 ^ 5 * sc.G ^ 5 ≤ sc.G ^ 30 := by
      have : sc.G ^ 30 = sc.G ^ 5 * sc.G ^ 25 := by ring
      rw [this]
      nlinarith [pow_pos hGPos5 5]
    nlinarith
  refine ⟨fun d => ?_, fun A X hAX => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => liftAdd a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (liftAdd p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [liftAdd]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [liftAdd]) rfl }
    have hPairAXXNondegenerate : Uniform2 (pair2 (fun o => liftAdd (A o) (X o)) X) := Locality.nondegenerate_comp_equiv hAX sh
    have hA : Uniform2 A := Locality.nondegenerate_fst_of_pair hAX
    have hX : Uniform2 X := Locality.nondegenerate_snd_of_pair hAX
    have hAs : Uniform2 fun o => liftAdd (A o) (X o) := Locality.nondegenerate_fst_of_pair hPairAXXNondegenerate
    obtain ⟨hx, hXAux⟩ := pathApprox_add_bounds sc.ω hS hGFourLeGThirty le_rfl hGThirtyPowTenLeLambda (hCertificate A hA) (hyR X hX)
    obtain ⟨hx', hJointEstimate⟩ := pathApprox_add_bounds sc.ω hS hGFourLeGThirty le_rfl hGThirtyPowTenLeLambda (hCertificate _ hAs) (hyR X hX)
    have h1 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hD (hξ A hA)
    have h2 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h1 (hξ _ hAs)
    have h3 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h2 (hy X hX)
    have h4 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h3 hXAux
    have hMostPrimesAux := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h4 hJointEstimate
    have hMostGoodPrimes : sc.ω.ForMostGoodPrimes (1 / 4 + ε + ε + ε + 1 / sc.G ^ 30 + 1 / sc.G ^ 30) fun P =>
        dist (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G ^ 30 := by
      refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hMostPrimesAux le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨hMain, hsA⟩, hAddClosed⟩, hSqrtBound⟩, hr0⟩, hr1⟩ := h
      have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.bounded2 P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', hPairEENondegenerate, hEA, hDetermined, hES⟩ := ModularReduction2.exists_reduced_coupled_residues hAX hτ1 hm hQ
      have hENondegenerate : Uniform2 E := Locality.nondegenerate_fst_of_pair hPairEENondegenerate
      have hEPrimeNondegenerate : Uniform2 E' := Locality.nondegenerate_snd_of_pair hPairEENondegenerate
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have hSumPairNondegenerate : Uniform2 (pair2 (fun o => E o + E' o) E') := Locality.nondegenerate_comp_equiv hPairEENondegenerate pl
      have hSumNondegenerate : Uniform2 fun o => E o + E' o := Locality.nondegenerate_fst_of_pair hSumPairNondegenerate
      have d1 := hsA E hENondegenerate hEA
      have d2 := hSqrtBound E' hEPrimeNondegenerate hDetermined
      have d3 := hAddClosed (fun o => E o + E' o) hSumNondegenerate hES
      have hMainEstimate := hMain E E' hPairEENondegenerate
      have hReducedAddDist : dist (w.A.restrictValue P (ξ.Y A) ⊞₂ w.A.restrictValue P (y.Y X))
          ((w.core P).shiftIncrement (xiLocal P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).pushforward_add]; exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add d1 d2)
      have hShiftedSumDist : dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o))) ⊞₂ w.A.restrictValue P (y.Y X))
          ((w.core P).shiftIncrement (xiLocal P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).pushforward_add]; exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add d3 d2)
      have hShiftIncrementDist : dist ((w.core P).shiftIncrement (xiLocal P E ⊞₂ yp P E'))
          ((w.core P).shiftIncrement (xiLocal P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).isometry_pushforward.dist_eq, dist_comm]; exact hMainEstimate
      have t1 := dist_triangle4 (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (w.A.restrictValue P (ξ.Y A) ⊞₂ w.A.restrictValue P (y.Y X))
        ((w.core P).shiftIncrement (xiLocal P E ⊞₂ yp P E')) ((w.core P).shiftIncrement (xiLocal P (fun o => E o + E' o) ⊞₂ yp P E'))
      have hDistSwapBound := (dist_comm _ _).le.trans hShiftedSumDist
      have hReverseDistBound := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).shiftIncrement (xiLocal P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o))) ⊞₂ w.A.restrictValue P (y.Y X))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X))
      have hReducedSumTriangle := dist_triangle (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).shiftIncrement (xiLocal P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G ^ 30 = 2 * (1 / sc.G ^ 30) := by ring
      have hDivEq5 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
      linarith
    have hPowSumLeFive : sc.G ^ 4 + sc.G ^ 4 + 1 / sc.G ^ 30 + 2 * (1 / sc.G) ≤ sc.G ^ 5 := by
      have h1 : 1 / sc.G ^ 30 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hOneLeG4
      have h2 : 1 / sc.G ≤ 1 := by rw [div_le_one hGPos5]; linarith
      have h3 : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG4
      rw [h3]
      nlinarith
    have key := w.dist_le_of_reductions_close (δ := 1 / sc.G) (S := sc.G ^ 5) (K := 1 / (8 * sc.G ^ 7)) hx hx'
      (by positivity) hPowSumLeFive hPowSumLeFive (by positivity) sc.ω hMostGoodPrimes (sum_error_lt_one hG hΛ hε hB₂)
    have hsq : Real.sqrt (8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7)) = (1 / sc.G) ^ 2 by field_simp <;> ring]
      exact Real.sqrt_sq (by positivity)
    have hRpowBound := small_error_le_cube_root hTrillionLeT sc.threshold_le_half (o := 0) (Real.rpow_nonneg (by linarith) _)
    have : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have hInvPowLeInv : 1 / sc.G ^ 30 ≤ 1 / sc.G := one_div_le_one_div_of_le hGPos5 (le_self_pow₀ hOneLeG4 (by norm_num))
    have hDivEq5 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
    have hSeventeenDiv : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end ZetaTheory.Full2
