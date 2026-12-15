/- Reading edition
A variant at the uniform scale G that bounds the reduction of sums, proves an explicit
error sum stays below one, and derives global closeness from compatible nearby prime
models.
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

theorem pathApprox_add_uniform (ω : PrimeWeights2) {a b : w.A.M.F} {G o : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 10 ≤ ω.Λ)
    (ha : w.PathApproximation a G G o) (hb : w.PathApproximation b G G o) :
    w.PathApproximation (a ⊞₂ b) (G + G + 1 / G) (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) (2 * o + 1 / G) ∧
      ω.ForMostGoodPrimes (1 / G) fun P => dist (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b) ≤ 4 * o + 2 / G := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, hVProp, hvb⟩ := hb
  have hGPos11 : 0 < G := by linarith
  have hδ1 : 1 / G ≤ 1 := by rw [div_le_one hGPos11]; linarith
  obtain ⟨z, hz, hZFirst, hZSecond⟩ :=
    exists_rat_box_sum_approx w.additionLawsExistIff ω hG le_rfl hδ1 le_rfl le_rfl le_rfl le_rfl hΛ hu hVProp
  have hAddDistLe : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (dist_box_eq_of_compatible u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / G := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, PrimeWeights2.ForMostGoodPrimes.mono ω hZSecond le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P z) ≤ 2 * o + 1 / G := by
    rw [dist_comm]; exact (w.reduceFiltration_dist_le P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.restrictValue P u ⊞₂ w.A.restrictValue P v) (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b) ≤ o + o :=
    (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ((w.reduceFiltration_dist_le P u a).trans hua) ((w.reduceFiltration_dist_le P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.restrictValue P (a ⊞₂ b)) (w.A.restrictValue P z) (w.A.restrictValue P u ⊞₂ w.A.restrictValue P v)
    (w.A.restrictValue P a ⊞₂ w.A.restrictValue P b)
  have e2 : 2 / G = 2 * (1 / G) := by ring
  linarith [hP.1]

theorem uniform_error_sum_lt_one {G Λ ε : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 20 ≤ Λ) (hε : ε ≤ 1 / 10) :
    1 / 4 + ε + ε + ε + 1 / G + 1 / G +
        ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
            2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) < 1 := by
  have hGPos11 : 0 < G := by linarith
  have hLogGLe : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hGPos11).trans (by linarith)
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have hTenPowSixLeGCube : (10 : ℝ) ^ 6 ≤ G ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  have hB : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) ≤ 10 ^ 5 * G ^ 2 := by
    have : 10 ^ 4 * (G + G + 1) * Real.log G ≤ 10 ^ 4 * (G + G + 1) * G :=
      mul_le_mul_of_nonneg_left hLogGLe (by positivity)
    nlinarith
  have hnum : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) ≤ 5000 * G ^ 5 := by
    have e1 : 2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) = 4000 * G ^ 5 := by field_simp; ring
    have e2 : 2 * (10 ^ 5 * G ^ 2) ≤ 1000 * G ^ 5 := by
      have : G ^ 5 = G ^ 2 * G ^ 3 := by ring
      rw [this]; nlinarith [pow_pos hGPos11 2]
    rw [e1]; linarith
  have hTenPowLeGPow : (10 : ℝ) ^ 22 ≤ G ^ 11 := by
    have : (100 : ℝ) ^ 11 ≤ G ^ 11 := pow_le_pow_left₀ (by norm_num) hG 11
    norm_num at this ⊢; linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 4) * Λ := by positivity
  have hGLogBound : ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have : 5000 * G ^ 5 ≤ 1 / 100 * (1 / (8 * G ^ 4) * Λ) := by
      rw [show 1 / 100 * (1 / (8 * G ^ 4) * Λ) = Λ / (800 * G ^ 4) by field_simp <;> norm_num]
      rw [le_div_iff₀ (by positivity)]
      have : 5000 * G ^ 5 * (800 * G ^ 4) = 4000000 * G ^ 9 := by ring
      rw [this]
      have hGPowSplit : G ^ 20 = G ^ 9 * G ^ 11 := by ring
      have : 4000000 * G ^ 9 ≤ G ^ 9 * G ^ 11 := by nlinarith [pow_pos hGPos11 9]
      linarith
    linarith
  have hInvGLe : 1 / G ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hGPos11 (by norm_num)]; linarith
  linarith

theorem error_le_inv_cbrt {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (hTLeG : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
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

theorem le_of_prime_models_small_offset (hT : PrimePowerApproximation.isAdmissible2 sc) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ sc.G sc.G o) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε)
    (hD : sc.ω.ForMostGoodPrimes (1 / 4) fun P => ApproxLe δ (xiPrime2 P) (yp P)) :
    Le liftAdd ξ y (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 1) := by
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hGPos11 : 0 < sc.G := by linarith
  have hTrillionLeT : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hGPowTwentyLeLambda : sc.G ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hGPos11.le ?_ 20) sc.lambdaLe
    rw [le_div_iff₀ sc.tPowInvPos]; nlinarith [mul_le_mul_of_nonneg_left he1 hGPos11.le]
  have hGPowTenLeLambda : sc.G ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hGPowTwentyLeLambda
  have hτ1 : τ' ≤ 1 := by
    refine hTauLe5.trans (le_trans sc.tauBound2 (pow_le_one₀ (div_nonneg sc.tPowInvPos.le (by linarith [sc.hundred_le_T])) ?_))
    rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T]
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
    obtain ⟨hx, hXCond⟩ := pathApprox_add_uniform sc.ω hG hGPowTenLeLambda (hAdmissible23 A hA) (hyR X hX)
    obtain ⟨hx', hXPrimeCond⟩ := pathApprox_add_uniform sc.ω hG hGPowTenLeLambda (hAdmissible23 _ hAs) (hyR X hX)
    have h1 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hD (hξ A hA)
    have h2 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h1 (hξ _ hAs)
    have h3 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h2 (hy X hX)
    have h4 := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h3 hXCond
    have hForMostComb := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h4 hXPrimeCond
    have hForMostGoodPrimes : sc.ω.ForMostGoodPrimes (1 / 4 + ε + ε + ε + 1 / sc.G + 1 / sc.G) fun P =>
        dist (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G := by
      refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hForMostComb le_rfl fun P hP h => ?_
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
          ((w.core P).shiftIncrement (xiPrime2 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).pushforward_add]; exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add d1 d2)
      have hShiftedSumDist : dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o))) ⊞₂ w.A.restrictValue P (y.Y X))
          ((w.core P).shiftIncrement (xiPrime2 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).pushforward_add]; exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add d3 d2)
      have hShiftIncrementDist : dist ((w.core P).shiftIncrement (xiPrime2 P E ⊞₂ yp P E'))
          ((w.core P).shiftIncrement (xiPrime2 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).isometry_pushforward.dist_eq, dist_comm]; exact hMainEstimate
      have t1 := dist_triangle4 (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (w.A.restrictValue P (ξ.Y A) ⊞₂ w.A.restrictValue P (y.Y X))
        ((w.core P).shiftIncrement (xiPrime2 P E ⊞₂ yp P E')) ((w.core P).shiftIncrement (xiPrime2 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have hDistSwapBound := (dist_comm _ _).le.trans hShiftedSumDist
      have hReverseDistBound := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).shiftIncrement (xiPrime2 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o))) ⊞₂ w.A.restrictValue P (y.Y X))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X))
      have hReducedSumTriangle := dist_triangle (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).shiftIncrement (xiPrime2 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G = 2 * (1 / sc.G) := by ring
      have hFourDivG : 4 / sc.G = 4 * (1 / sc.G) := by ring
      linarith
    have hS : sc.G + sc.G + 1 / sc.G + 2 * (1 / sc.G) ≤ sc.G ^ 2 := by
      have : 1 / sc.G ≤ 1 := by rw [div_le_one hGPos11]; linarith
      nlinarith
    have key := w.dist_le_of_reductions_close (δ := 1 / sc.G) (S := sc.G ^ 2) (K := 1 / (8 * sc.G ^ 4)) hx hx'
      (by positivity) hS hS (by positivity) sc.ω hForMostGoodPrimes (uniform_error_sum_lt_one hG hGPowTwentyLeLambda hε)
    have hsq : Real.sqrt (8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4)) = (1 / sc.G) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have hFromHo := error_le_inv_cbrt hTrillionLeT sc.threshold_le_half ho
    have : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have hFourDivG : 4 / sc.G = 4 * (1 / sc.G) := by ring
    have hSeventeenDiv : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end ZetaTheory.Full2
