/- Reading edition
Constructs a bounded test function on G when zero multiplicities at height γ fail
positivity, yielding a negative quadratic upper bound on the main functional and a
matching quadratic energy bound.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.Zeta.I.InducedCharacterStatements
public import P.Zeta.N.NegativeTargetCorrelationEstimate
public import P.Zeta.T.TargetSpectralIntegralEstimates

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem LogDerivDecomposition.exists_neg_target_of_not_pos_type (D : LogDerivDecomposition sh) (h0 : ∑ σ : G, D.weightedZeroMultiplicity 0 σ = 0) {γ : ℝ}
    (hγ : ¬ isPositiveType (D.weightedZeroMultiplicity γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.explicitFormulaPairing T δ (target γ ψ u0 T) ≤ -(κ * logScaleBound u0 T ^ 2) + C * (logScaleBound u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.weightedL2Energy T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logScaleBound u0 T ^ 2) := by
  obtain ⟨ψ, hψ, hKappa, hKappaPos, C0, hC0Spec⟩ := SpectralPositivity.exists_target_negative_quadratic_bound D h0 hγ
  obtain ⟨C1, hC1Pos, hOneLe⟩ := SpectralPositivity.exists_target_spectral_bounds D γ hψ
  refine ⟨ψ, hψ, Real.pi * hKappa, mul_pos Real.pi_pos hKappaPos, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 hTBound => ?_⟩
  have huZeroPos : 0 < u0 := by linarith
  have hTNonneg : 0 ≤ T := by linarith
  obtain ⟨fibreInterpInt, hS⟩ := hOneLe T u0 hu0 hTBound
  have hB0 : 0 ≤ logScaleBound u0 T :=
    (Real.log_nonneg one_le_two).trans (SpectralPositivity.log_two_le_weight_mass hu0 hTBound)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le hTNonneg] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hTNonneg] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, hDelta0Pos, hδ⟩ := fibreInterpInt
    refine ⟨δ0, hDelta0Pos, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (hC0Spec u0 T huZeroPos hTNonneg) Real.pi_pos.le
    have f1 : Real.pi * C0 * (logScaleBound u0 T + 1) ≤ |Real.pi * C0| * (logScaleBound u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (logScaleBound u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (logScaleBound u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(hKappa * logScaleBound u0 T ^ 2) + C0 * (logScaleBound u0 T + 1)) =
        -(Real.pi * hKappa * logScaleBound u0 T ^ 2) + Real.pi * C0 * (logScaleBound u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (logScaleBound u0 T + 1) =
        |Real.pi * C0| * (logScaleBound u0 T + 1) + C1 * (logScaleBound u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end ZetaTheory
