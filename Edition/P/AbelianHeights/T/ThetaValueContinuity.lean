/- Reading edition
Proves that theta series with rational characteristics are jointly continuous in the
period matrix and argument on the Siegel upper half space, then extends this to the scaled
theta value map.
-/

module

public import P.AbelianHeights.S.ScaledThetaTopologyHypotheses
public import P.AbelianHeights.T.ThetaSeriesJointSmoothness
public import P.AbelianHeights.R.ReducedChartPartialInversion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g : ℕ}

private theorem thetaSeries_continuousOn (M : ℕ) (c : ThetaCharacteristic g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M p.1 p.2 c)
      {p | sourceSiegel p.1} := by
  rintro ⟨τ₀, z₀⟩ hTau
  obtain ⟨ε, hε, -, hC⟩ := thetaSeries_contDiff_joint g M τ₀ hTau
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : SymmetricIndex g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (symmetricMatrixCoords (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [symmetricMatrixCoords, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (symmetricMatrixCoords (τ₀ - τ₀), z₀) = ((0 : SymmetricIndex g → ℂ), z₀) := by
    congr 1
    funext q
    simp [symmetricMatrixCoords]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change thetaSeries M p.1 p.2 c =
      thetaSeries M (τ₀ + symmetricMatrixOfCoords (symmetricMatrixCoords (p.1 - τ₀))) p.2 c
    rw [matrix_of_symmetric_coords (hp.1.sub hTau.1), add_sub_cancel]
  · change thetaSeries M τ₀ z₀ c =
      thetaSeries M (τ₀ + symmetricMatrixOfCoords (symmetricMatrixCoords (τ₀ - τ₀))) z₀ c
    rw [matrix_of_symmetric_coords (hTau.1.sub hTau.1), add_sub_cancel]

theorem scaled_theta_values_continuousOn : scaledThetaContinuousOn := by
  intro g M
  have hθ : ∀ c : ThetaCharacteristic g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => thetaSeries M p.1 p.2.1 c)
      {p | sourceSiegel p.1} := fun c =>
    (thetaSeries_continuousOn M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | sourceSiegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : ThetaCharacteristic g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => thetaSeries M p.1 0 c)
      {p | sourceSiegel p.1} := fun c =>
    (thetaSeries_continuousOn M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | sourceSiegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [scaledThetaConstantsAndValues, thetaConstantVector, thetaConstant]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [scaledThetaConstantsAndValues]

end ArithmeticCore.AbelianHeights2
