/- Reading edition
Gives congruence and monotonicity facts for prime-wise approximation predicates and
numerical bounds on the error levels in terms of T and Θ, including that good primes
exceed r.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ScaleParameterBounds2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem approx_congr_on_nondegenerate {τ' e : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp ypAlt : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : HasPrimewiseApproximation sc τ' y yp e) (heq : ∀ P E, Uniform2 E → yp P E = ypAlt P E) : HasPrimewiseApproximation sc τ' y ypAlt e :=
  fun X hX => PrimeWeights2.ForMostGoodPrimes.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem approx_congr_on_good_primes {τ' e : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp ypAlt : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : HasPrimewiseApproximation sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, ypAlt P = yp P) : HasPrimewiseApproximation sc τ' y ypAlt e :=
  fun X hX => PrimeWeights2.ForMostGoodPrimes.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem finite_place_valuation_ring_mono {τ' e e' : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : HasPrimewiseApproximation sc τ' y yp e) (he : e ≤ e') : HasPrimewiseApproximation sc τ' y yp e' :=
  fun X hX => PrimeWeights2.ForMostGoodPrimes.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem ten_pow_mul_rpow_neg_le {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTPos4.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add hTPos4]
        ring_nf

theorem errLevel_six_le_theta_pow {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have hThetaPos : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold PrimePowerApproximation.lowDigitSum
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
        push_cast
        ring_nf

theorem errLevel_five_bounds (hT : PrimePowerApproximation.isAdmissible2 sc) :
    10 * PrimePowerApproximation.lowDigitSum sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧
      1 / sc.T ≤ 10 * PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have h1 := ten_pow_mul_rpow_neg_le (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := ten_pow_mul_rpow_neg_le (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  rw [Real.rpow_neg hTPos4.le, Real.rpow_one] at h5
  have hTNegRpowNonneg : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold PrimePowerApproximation.lowDigitSum
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem scaled_errLevel_one_le_six (hT : PrimePowerApproximation.isAdmissible2 sc) {Z x : ℝ} {r : ℕ} (hZLe5 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (hRLeZ : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (hXLeZ2 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 1 * x)) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hZNonneg : 0 ≤ Z := hr0.trans hRLeZ
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ hZNonneg hZLe5 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast hTPos4.le]; norm_num
  have hLowDigitSumOne : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hRpowProductEq : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  have hfin := ten_pow_mul_rpow_neg_le (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul hRLeZ hXLeZ2 hx0 hZNonneg
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [hLowDigitSumOne]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [hRpowProductEq]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = PrimePowerApproximation.lowDigitSum sc 6 := rfl

theorem window_scale_bounds_exist_R {c : ℕ} {g : ExtendedGridPoint} (hW : GridParameters c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, hExpKetaLeT, hTPowLeBeta, -, -, -, -, -⟩ := hW
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  have hOneLeBetaT9 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeBetaT9).trans hG
  have hIndexLeK : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hExpIndexEtaLeT : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hIndexLeK g.etaPos.le)).trans hExpKetaLeT
  have hTSqLeBeta : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ hOneLeT5 hc).trans hTPowLeBeta
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) hOneLeExpIndexEta
  have hHundredTLeSq : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeT hTPos4.le
  have hTLeVarpi : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpIndexEtaLeT (by linarith)
    have hBetaTLeG := (pow_le_pow_right₀ hOneLeBetaT9 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at hBetaTLeG
    rw [hϖ]
    linarith
  refine ⟨hTLeVarpi, hVarpiLeG, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right hVarpiLeG (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have hOneLeGCube : 1 ≤ sc.G ^ 3 := one_le_pow₀ hOneLeG
  have hHundredLeG : (100 : ℝ) ≤ sc.G := le_trans hHundredLeT sc.threshold_le_half
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right hHundredLeG (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem good_primes_exceed_r {c : ℕ} {g : ExtendedGridPoint} (hW : GridParameters c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, hTPowLeBeta, hBetaUpper, -, hlo, hThin, -⟩ := hW
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  have hOneLeBetaT9 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hBetaTLePow := pow_le_pow_right₀ hOneLeBetaT9 hc
  rw [pow_one] at hBetaTLePow
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos4.le hOneLeBeta3
  have hrLeLo : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (hThin P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact hrLeLo
    exact_mod_cast this
  omega

theorem theta_pow_neg_gap_bounds {Θ : ℝ} (hConstLeHundredPow : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have hThetaNegPowSplit : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hThetaPos, Real.rpow_neg hThetaPos.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have hThousandLeThetaFifth : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hConstLeHundredPow 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [hThetaNegPowSplit]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hThousandLeThetaFifth) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end ZetaTheory.Full2.ScaleParameterBounds2
