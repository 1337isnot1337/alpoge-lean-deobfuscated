/- Reading edition
Proves the scalar multiplier in the symplectic theta transformation law is continuous on
the Siegel upper half space, using continuity of theta functions and the action of
symplectic matrices.
-/

module

public import P.AbelianHeights.T.ThetaTransformationMultiplierStatementsPart2
import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
import P.AbelianHeights.T.ThetaSeriesJointSmoothness
import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex FaltingsHeightBounds

variable {g : ℕ}

private lemma perturbedPeriod_coords_sub {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hSymm10 : τ₀.IsSymm) : perturbedPeriod τ₀ (symmetricMatrixCoords (τ - τ₀)) = τ := by
  change τ₀ + symmetricMatrixOfCoords (symmetricMatrixCoords (τ - τ₀)) = τ
  rw [matrix_of_symmetric_coords (hτ.sub hSymm10)]
  abel

private lemma continuous_symmetricMatrixCoords : Continuous (symmetricMatrixCoords (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold symmetricMatrixCoords
  split_ifs <;> fun_prop

private theorem continuousOn_thetaSeries (M : ℕ) (c : ThetaCharacteristic g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c)
      {x | sourceSiegel x.1} := by
  intro x₀ hx₀
  have hSourceAtPoint : sourceSiegel x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := thetaSeries_contDiff_joint g M x₀.1 hSourceAtPoint
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (SymmetricIndex g → ℂ) × (Fin g → ℂ) :=
    fun x => (symmetricMatrixCoords (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_symmetricMatrixCoords.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : symmetricMatrixCoords (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [symmetricMatrixCoords]
  have hmem : φ x₀ ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : sourceSiegel x.1 := hx
    simp only [Function.comp_apply, φ, perturbedPeriod_coords_sub hx'.1 hSourceAtPoint.1]
  · simp only [Function.comp_apply, φ, perturbedPeriod_coords_sub hSourceAtPoint.1 hSourceAtPoint.1]

private lemma continuousAt_symplecticDenominator_inv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹) τ₀ := by
  have hu := (symplectic_action_well_defined g γ hγ τ₀ hSymm10).1
  have hd : Continuous (symplecticDenominator γ) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuousAt_denominator_inv_transpose
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAt_symplecticDenominator_inv hγ hSymm10)

private lemma continuousAt_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (siegelAction γ) τ₀ := by
  have hn : Continuous (symplecticNumerator γ) := by
    unfold symplecticNumerator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuousAt_symplecticDenominator_inv hγ hSymm10))

private theorem continuousOn_theta_transform_scalar {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : ThetaCharacteristic g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, sourceSiegel τ → ∀ z c,
      thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c) :
    ContinuousOn S {τ | sourceSiegel τ} := by
  intro τ₀ hSymm10
  have hSourceAtTau : sourceSiegel τ₀ := hSymm10
  let c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := theta_not_identically_zero g M τ₀ hSourceAtTau c₀
  have hθ := continuousOn_thetaSeries M c₀
  have hP := continuousAt_denominator_inv_transpose hγ hSourceAtTau
  have hden : ContinuousWithinAt (fun τ => thetaSeries M τ z₀ c₀) {τ | sourceSiegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) hSourceAtTau)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have hContinuousMulVec : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hContinuousAtPair : ContinuousAt (fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuousAt_siegelAction hγ hSourceAtTau).prodMk (hContinuousMulVec.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | sourceSiegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c₀)
      (f := fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (symplectic_action_well_defined g γ hγ τ₀ hSourceAtTau).2.1) hContinuousAtPair.continuousWithinAt
      (fun τ (hτ : sourceSiegel τ) => (symplectic_action_well_defined g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have hCompContinuousWithin := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | sourceSiegel τ})
  have hEventuallyNeZero : ∀ᶠ τ in nhdsWithin τ₀ {τ | sourceSiegel τ}, thetaSeries M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((hCompContinuousWithin.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hEventuallyNeZero, self_mem_nhdsWithin] with τ hτ hScaledLe2
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ hScaledLe2 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ hSourceAtTau z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem theta_multiplier_continuous :
    doubleLevelFromCharacterTransform := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : sourceSiegel τ then (hτ τ h).choose else 0
  have hS : ∀ τ, sourceSiegel τ → S τ ≠ 0 ∧ ∀ z c,
      thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuousOn_theta_transform_scalar hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (symplecticDenominator γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (symplecticDenominator γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuousAt_denominator_inv_transpose hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuousAt_denominator_inv_transpose hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end ArithmeticCore.AbelianHeights2
