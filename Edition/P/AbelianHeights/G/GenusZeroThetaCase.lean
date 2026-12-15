/- Reading edition
Handles genus zero, where every theta series and Galois twist phase equals one, so the
required statement holds trivially with the identity scaling.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private lemma theta_series_genus_zero (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : ThetaCharacteristic 0 M) : thetaSeries M τ z c = 1 := by
  simp [thetaSeries, tsum_fintype]

private lemma galois_twist_phase_genus_zero (M k : ℕ) (c : ThetaCharacteristic 0 M) :
    galoisTwistPhase M k c = 1 := by
  simp [galoisTwistPhase]

theorem genus_zero_case : GenusZeroAutThetaTransformation := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [thetaConstant, theta_series_genus_zero, galois_twist_phase_genus_zero]
  · simp only [theta_series_genus_zero, galois_twist_phase_genus_zero, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end ArithmeticCore.AbelianHeights2
