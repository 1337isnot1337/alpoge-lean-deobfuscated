/- Reading edition
For Re s > 1, write L(s,χ) = exp(P(s) + h(s)), where P is the prime sum
and h collects the higher prime powers. For nonprincipal χ the kernel
hypothesis supplies a continuation of −P′ to Re s > 1/2. The exponential
continuation lemma applies with pole order zero. Its nonvanishing function
agrees with L on Re s > 1, hence throughout the larger half-plane.
-/

module

public import P.ZeroEstimates.C.CharacterLogPrimeSeriesContinuation
public import P.ZeroEstimates.P.PoleRemovedExponentialContinuation
public import P.ZeroEstimates.P.PrimeDirichletSeriesDerivative
public import P.ZeroEstimates.D.DirichletEulerLogRemainder
public import P.ZeroEstimates.H.HolomorphicHalfPlaneGluing

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem nonprincipal_lfunction_ne_zero_of_kernel (hB : galoisShareKernelHypothesis) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, hWeightedSumHolomorphic, hWeightedPrimeSeries⟩ := character_log_prime_sum_extension hB hχ
  obtain ⟨h, hRemainderHolomorphic, hEulerExponential⟩ := lfunction_exp_prime_sum_add_holomorphic χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := has_deriv_at_prime_dirichlet_series (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [hWeightedPrimeSeries w hw]
    simpa using hd
  obtain ⟨Z, hExtensionHolomorphic, hExtensionAgrees, hZne⟩ := exists_nonzero_extension_mul_pow 0 hRemainderHolomorphic hWeightedSumHolomorphic hP hEulerExponential
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hExtensionEqL := eqOn_half_plane_of_eq_re_gt_one (by norm_num) hExtensionHolomorphic hL
    (fun w hw => by simpa using hExtensionAgrees w hw)
  rw [← hExtensionEqL hs]
  exact hZne s hs

end ZeroEstimates.FieldBounds
