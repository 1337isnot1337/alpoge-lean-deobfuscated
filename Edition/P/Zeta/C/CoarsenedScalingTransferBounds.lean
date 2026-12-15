/- Reading edition
Defines a coarsened scaling parameter tuple by rescaling temperature and growth exponents,
verifies all required parameter inequalities, and transfers approximate comparison and
fixed-projection norm bounds between global graded families and prime-indexed models.
-/

module
public import P.Zeta.D.DirectPrimeApproximateComparisonTransfer
public import P.Zeta.U.UniformScaleGlobalApproximation
public import P.Zeta.F.FixedProjectionSmallness
import P.Zeta.A.ActionComparisonCalculus
import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
namespace GradedTransfer
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem le_rpow_of_pow_le_of_inv_le {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (hPowLe41 : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) hPowLe41 (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem one_le_T (sc : InfiniteDepthScaling) : 1 ≤ sc.T := by linarith [sc.hundred_le_T]

theorem T_rpow_one_div_two_hundred_le (sc : InfiniteDepthScaling) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_T sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem hundred_le_T_rpow_inv_200 (hT : PrimePowerApproximation.isAdmissible2 sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine le_rpow_of_pow_le_of_inv_le (N := 200) (by norm_num) (by norm_num) (one_le_T sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def rescaleDepth (sc : InfiniteDepthScaling) (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (one_le_T sc) (by norm_num))
  hundred_le_T := hundred_le_T_rpow_inv_200 hT
  threshold_le_half := (T_rpow_one_div_two_hundred_le sc).trans (sc.threshold_le_half.trans (le_self_pow₀ (by linarith [sc.hundred_le_T, sc.threshold_le_half]) (by norm_num)))
  tPowInvPos := sc.tPowInvPos
  power_bound := sc.power_bound.trans (one_div_le_one_div_of_le (by linarith [hundred_le_T_rpow_inv_200 hT]) (T_rpow_one_div_two_hundred_le sc))
  tauPos := sc.tauPos
  tauBound2 := sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le (by linarith [sc.hundred_le_T]))
    (div_le_div_of_nonneg_left sc.tPowInvPos.le (by linarith [hundred_le_T_rpow_inv_200 hT]) (T_rpow_one_div_two_hundred_le sc)) 4)
  lambdaLe := hΛ

theorem coarsen_lambda_bound {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have hTPos4 : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hGPos11 : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hOneLeG9 : 1 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hGPos11 _) (pow_nonneg hTPos4 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos4 sc.threshold_le_half ce) (pow_nonneg hGPos11 _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ hOneLeG9 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem coarsenBoundary_valid (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (hLogLeZ : sc.n * Real.log sc.Y ≤ Z) : PrimePowerApproximation.isAdmissible2 (rescaleDepth sc hT hΛ) := by
  have hScaleEstimate := one_le_T sc
  have hTPos4 : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := le_rpow_of_pow_le_of_inv_le (N := 200) (by norm_num) (by positivity) hScaleEstimate
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul hTPos4]
    exact hLogLeZ.trans (le_rpow_of_pow_le_of_inv_le (N := 1000000) (by norm_num) (by linarith) hScaleEstimate hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul hTPos4]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le hScaleEstimate (by norm_num))

theorem le_coarsen_T_rpow_inv_1000 (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (rescaleDepth sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_T])]
  exact hx.trans (le_rpow_of_pow_le_of_inv_le (N := 1000000) (by norm_num) hDataZ (one_le_T sc) hZT (by norm_num))

theorem le_coarsen_T_rpow_neg_half (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (rescaleDepth sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_T])]
  convert ho using 2
  norm_num

theorem coarsen_err_one_le_six (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    PrimePowerApproximation.lowDigitSum (rescaleDepth sc hT hΛ) 1 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  unfold PrimePowerApproximation.lowDigitSum
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_T])]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_T sc) (by norm_num)

theorem G_pow_five_le_coarsen_G (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (rescaleDepth sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.hundred_le_T, sc.threshold_le_half]) (by norm_num)

theorem coarsen_G_mul_T_pow_le_lambda (hT : PrimePowerApproximation.isAdmissible2 sc) (hLambdaLarge2 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((rescaleDepth sc hT hLambdaLarge2).G * (rescaleDepth sc hT hLambdaLarge2).T) ^ 280 ≤ (rescaleDepth sc hT hLambdaLarge2).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have hGPos11 : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hOneLeG9 : 1 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hGPos11 _) (Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _))
          (mul_le_mul_of_nonneg_left ((T_rpow_one_div_two_hundred_le sc).trans sc.threshold_le_half) (pow_nonneg hGPos11 _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ hOneLeG9 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem dropUnit (hT : PrimePowerApproximation.isAdmissible2 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (hLogLeZ : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ) (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le liftAdd ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 5) (sc.G ^ 31) o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (2 * ε + PrimePowerApproximation.lowDigitSum sc 6) fun P => ApproxLe (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 6) (xiPrime2 P) (yp P) := by
  have hLambdaLarge2 := coarsen_lambda_bound he hΛ
  have hZNonneg7 : 0 ≤ Z := by linarith
  have hCoarsen := coarsen_err_one_le_six hT hLambdaLarge2
  have hD := approx_le_zero_of_le_partition (sc := rescaleDepth sc hT hLambdaLarge2) (coarsenBoundary_valid hT hLambdaLarge2 hDataZ hZT hLogLeZ) hτ hTauLe5
    (le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT hCardSigmaBound) hq (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hlq α)) hQ
    (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hLogQBound7 α)) hle (le_coarsen_T_rpow_neg_half hT hLambdaLarge2 ho)
    (TransferCertificate.pathApprox_mono hAdmissible23 (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl)
    (TransferCertificate.pathApprox_mono hyR (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl) hXiPrimeEqv hYPrimeEqv hξ hy
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem coarsen_approxLe_add_partition (hT : PrimePowerApproximation.isAdmissible2 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (hLogLeZ : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ) (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le liftAdd ξ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 5) (sc.G ^ 31) o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (2 * ε + PrimePowerApproximation.lowDigitSum sc 6) fun P => ApproxLe (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 6) (xiPrime2 P)
      (fun E => coneSum Finset.univ (fun α => θ • partitionValue (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have hLambdaLarge2 := coarsen_lambda_bound he hΛ
  have hZNonneg7 : 0 ≤ Z := by linarith
  have hCoarsen := coarsen_err_one_le_six hT hLambdaLarge2
  have hD := approxLe_add_partition_of_le (sc := rescaleDepth sc hT hLambdaLarge2) (coarsenBoundary_valid hT hLambdaLarge2 hDataZ hZT hLogLeZ) hτ hTauLe5
    (le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT hCardSigmaBound) hq (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hlq α)) hQ
    (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hLogQBound7 α)) θ (le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT hθ) hle (le_coarsen_T_rpow_neg_half hT hLambdaLarge2 ho)
    (TransferCertificate.pathApprox_mono hAdmissible23 (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl)
    (TransferCertificate.pathApprox_mono hyR (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl) hXiPrimeEqv hYPrimeEqv hξ hy
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : PrimePowerApproximation.isAdmissible2 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (hLogLeZ : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ) (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 5) (sc.G ^ 31) o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε)
    (hD : sc.ω.ForMostGoodPrimes (1 / 4) fun P => ApproxLe δ (xiPrime2 P) (yp P)) :
    Le liftAdd ξ y (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 6) := by
  have hLambdaLarge2 := coarsen_lambda_bound he hΛ
  have hZNonneg7 : 0 ≤ Z := by linarith
  have hCoarsen := coarsen_err_one_le_six hT hLambdaLarge2
  have hU := le_of_prime_models_small_offset (sc := rescaleDepth sc hT hLambdaLarge2) (coarsenBoundary_valid hT hLambdaLarge2 hDataZ hZT hLogLeZ) hτ hTauLe5
    (le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT hCardSigmaBound) hq (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hlq α)) hQ
    (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hLogQBound7 α)) hε (le_coarsen_T_rpow_neg_half hT hLambdaLarge2 ho)
    (TransferCertificate.pathApprox_mono hAdmissible23 (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl)
    (TransferCertificate.pathApprox_mono hyR (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl) hXiPrimeEqv hYPrimeEqv hξ hy hD
  exact TransferCertificate.le_mono_error2 hU (by linarith)

theorem norm_fixedProj_le_for_most_primes (hT : PrimePowerApproximation.isAdmissible2 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hDataZ : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (hLogLeZ : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ) (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : StructuralData w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hYPrimeEqv : ∀ P, Eqv (yp P))
    (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (ε + PrimePowerApproximation.lowDigitSum sc 6) fun P =>
      ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E → norm2 (fixedProj (yp P E)) ≤ ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 6 := by
  have hLambdaLarge2 := coarsen_lambda_bound he hΛ
  have hZNonneg7 : 0 ≤ Z := by linarith
  have hCoarsen := coarsen_err_one_le_six hT hLambdaLarge2
  have hN := fixedProj_norm_small_of_compat (sc := rescaleDepth sc hT hLambdaLarge2) (coarsenBoundary_valid hT hLambdaLarge2 hDataZ hZT hLogLeZ)
    (coarsen_G_mul_T_pow_le_lambda hT hLambdaLarge2 hΛ) hτ hTauLe5
    (le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT hCardSigmaBound) hq (fun α => le_coarsen_T_rpow_inv_1000 hT hLambdaLarge2 hZNonneg7 hZT (hlq α)) (le_coarsen_T_rpow_neg_half hT hLambdaLarge2 ho)
    (TransferCertificate.pathApprox_mono hyR (G_pow_five_le_coarsen_G hT hLambdaLarge2) le_rfl le_rfl) hYPrimeEqv hy
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end GradedTransfer
end ZetaTheory.Full2
