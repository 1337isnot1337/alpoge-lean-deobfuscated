/- Reading edition
With DegreeEstimates and 10 ≤ C₀, builds eventual GridApproximation and bounds
interpolation degree and reduction. Bounds prime-step orbit shift by RMS and mod-P error.
-/

module

public import P.PrimeCoordinates.I.IntegralOrbitInterpolationEstimates
public import P.PrimeCoordinates.S.SamplingCollisionsAndPrimeSpacedPairs
public import P.PrimeCoordinates.F.ForwardStepScaleAndSampleBounds

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone GenericFiberSampling

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

structure GridApproximation (d : DegreeTheory A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.exceptionRateNNReal 16
  high : (r : ℝ) * s.exceptionRateNNReal 16 ≤ R + 3 * s.lam * s.t + s.invLambdaPow 16
  fin : A.isFiniteBasic z₀
  discreteBounded : IsDiscreteBounded z₀ (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.firstMoment| ≤ 2 * s.invLambdaPow 16
  dist_le : dist z₀ (y ⊞₂ upperScaleNN s.etaOfScale s.lam • G) ≤ 3 * s.invLambdaPow 16
  red : ForMostGoodPrimes (s.invLambdaPow 16) fun p : PrimeInDyadicInterval C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ upperScaleNN s.etaOfScale s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.invLambdaPow 16

theorem IsRat.radius_nonneg3 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (normOf_nonneg y).trans (h.range.norm_le_of_boundedBy A.mass).1

theorem exists_grid_approximation (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, GridApproximation d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := exists_rat_approx_add_reduction hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, eventually_le_log 5, eventually_mul_log_pow_le_lambda 2 1, eventually_le_lambda 4, eventually_mul_lambda_pow_le_J 2 (c + 1), eventually_le_J 1, eventually_invPowers_pos_antitone]
    with s box ht hl hFourLeLam hTwoLamPowLeJ hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := upperScaleNN_le_two_mul (zero_le_one.trans l₁) (by linarith)
  have hLamMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have hJLeCube : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (upperScaleNN s.etaOfScale s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have hLamMulLeCube : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (upperScaleNN s.etaOfScale s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, hDistW, red⟩ := box y _ R _ D _ hy (hG.smul hA (upperScaleNN s.etaOfScale s.lam)) (hR.trans (hLamMono (by norm_num)))
    (range.trans (hLamMulLeCube.trans (hLamMono (by norm_num)))) (hD.trans hJLeCube) (height.trans (hTwoLamPowLeJ.trans hJLeCube))
  have pos : 0 < s.invLambdaPow 16 := anti.2.2.1 16
  have one : s.invLambdaPow 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.radius_nonneg3 hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.invLambdaPow 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.invLambdaPow 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.invLambdaPow 16 ≤ R + 3 * s.lam * s.t + s.invLambdaPow 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, hDiscrete, ht', hDistZW, mean⟩ := hw.discretize hA pos (R' := r * s.invLambdaPow 16) (by nlinarith)
  rw [← coe_exceptionRateNNReal (zero_le_one.trans l₁)] at low hDiscrete
  refine ⟨r, z₀, low, (coe_exceptionRateNNReal (zero_le_one.trans l₁) 16).symm ▸ high, fin, hDiscrete, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [hLamMono (show c + 1 ≤ c + C' + 1 by omega), hLamMono (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ upperScaleNN s.etaOfScale s.lam • G)]
  · rw [ArithmeticModel.reduce_smul] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ upperScaleNN s.etaOfScale s.lam • A.reduceFiltration p.1 G),
      lipschitz_reduce p.1 z₀ w]

theorem orbit_interpolation_degree_reduction (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.floorJPower C₀ + 1) → RenamingGroup) (σ : Fin (2 * r) → Fin (s.floorJPower C₀ + 1)), A.isFiniteBasic z₀ →
    IsDiscreteBounded z₀ (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16) → (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (castSuccIndex ℚ ∘ σ) →
    A.isFiniteBasic (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    ForMostGoodPrimes (s.invLambdaPow 21) fun p : PrimeInDyadicInterval C₀ s.J => Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algClosureZMod p.1) ≠ castSuccIndex _ (σ v)) →
      dist (A.reduceFiltration p.1 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ x))
        (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.invLambdaPow 21 := by
  filter_upwards [reduction_genericFiber_close hA h₀ 21, eventually_forward_sample_bounds h₀, eventually_le_lambda 2, eventually_le_lambda (4 * C), eventually_mul_lambda_pow_le_J 1 16, eventually_le_J 1, eventually_invPowers_pos_antitone]
    with s fib sizes hl hC hLamPowLeJ hJ₁ anti r z₀ g σ fin hDiscrete hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_exceptionRateNNReal l₀.le]; exact anti.2.2.1 16
  have one : (s.exceptionRateNNReal 16 : ℝ) ≤ 1 := by rw [coe_exceptionRateNNReal l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨hFinZero, ht⟩ := interpolation_zero_finite_degree g hA pos fin hDiscrete h
  refine ⟨hFinZero, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.exceptionRateNNReal 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := shifted_steps_finite_and_degree g (σ := σ) hA pos fin hDiscrete
  obtain ⟨E, hE, hH, hg⟩ := exists_integral_successor_data h h₁
  have totalRadius : E.totalRadius = 2 * r := by simp [hE, LocalModels.Data2.totalRadius, chartData3]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.exceptionRateNNReal 16 : ℝ) * s.lam ^ 16 = 1 := by rw [coe_exceptionRateNNReal l₀.le]; exact exceptionRate_add_mul_pow l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (dist_reduce_interpolation_le g p.1 h h' hE hg hp x hx).trans ?_
  · rw [totalRadius, pow_succ']
    push_cast
    gcongr
  · rw [totalRadius, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem orbit_interpolation_estimate {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : EquivariantModel K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → RenamingGroup) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := genericFiberPoint W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      norm2 z₀ ^ 2 - norm2 (ξ 0) ^ 2 + 2 * (norm2 (ξ 0) ^ 2 - 𝔼 i, pairing2 (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = norm2 z₀ ^ 2 + norm2 (ξ 0) ^ 2 - 2 * pairing2 (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self (g i • z₀), inner_smul_smul2, inner_self, norm_sample_filtration_eq W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem prime_orbit_displacement_le (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → RenamingGroup}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (reducedMap : algClosureZMod P → (A.res P).M.F)
    (c : Fin k → algClosureZMod P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : algClosureZMod P) ≠ c v) → dist (A.reduceFiltration P (ξ x)) (reducedMap x) ≤ δ) :
    dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (castSuccIndex ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := exists_prime_spaced_pair_rms_le (K := algClosureZMod P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (castSuccIndex ℚ i))
  have hCastSuccEq : (((i' : ℕ) + 1 : ℕ) : algClosureZMod P) = (((i : ℕ) + 1 : ℕ) : algClosureZMod P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (algClosureZMod P) P, add_zero]
  have h₁ : dist (A.reduceFiltration P (ξ (castSuccIndex ℚ i))) (reducedMap _) ≤ δ := h _ off
  have h₂ : dist (A.reduceFiltration P (ξ (castSuccIndex ℚ i'))) (reducedMap _) ≤ δ := h _ (hCastSuccEq ▸ off)
  have d₁ := lipschitz_reduce P (ξ (castSuccIndex ℚ i)) (g (i + 1) • z₀)
  have d₂ := lipschitz_reduce P (g (i' + 1) • z₀) (ξ (castSuccIndex ℚ i'))
  have shift : dist (g (i' + 1) • A.reduceFiltration P z₀) (g (i + 1) • A.reduceFiltration P z₀) = dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [hCastSuccEq] at h₂
  rw [reduce_smul_action, dist_comm (ξ _)] at d₁
  rw [reduce_smul_action] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (castSuccIndex ℚ i'))) (reducedMap ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.reduceFiltration P z₀)
  have t₂ := dist_triangle_left (reducedMap ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (castSuccIndex ℚ i)))
  linarith

end AuxiliaryTheory.PrimeCoordinates.ForwardStep
