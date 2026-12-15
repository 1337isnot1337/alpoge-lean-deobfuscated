/- Reading edition
Proves that evaluating polynomials at entire analytic functions on ℂ^g has a prime kernel,
and applies it to show the ideal of relations among twisted theta functions is prime.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Filter Topology

private theorem analyticOnNhd_eval_polynomial {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hWitness : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (hWitness c)

private theorem ker_eval_analytic_isPrime {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hWitness : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra hNonzero
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at hNonzero
  obtain ⟨hP, hQ⟩ := hNonzero
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have hPhiP := analyticOnNhd_eval_polynomial v hWitness P
  have hPhiQ := analyticOnNhd_eval_polynomial v hWitness Q
  have hPNeEventually : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (hPhiP z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have hQEventuallyZero : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [hPNeEventually] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have hQZeroOn := hPhiQ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) hQEventuallyZero
  exact hQ (funext fun z => hQZeroOn (Set.mem_univ z))

theorem thetaRelationIdeal_isPrime : ThetaIdealPrimeReduction := by
  intro hθ g M τ σ ε hτ
  refine ker_eval_analytic_isPrime _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end ArithmeticCore.AbelianHeights2
