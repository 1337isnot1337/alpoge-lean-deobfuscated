/- Reading edition
Assuming band approximant existence and sufficiently large scale parameters, proves a
lower bound on the pairing functional evaluated at the initial scaled hybrid gather image
up to an inverse power error.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint
public import P.Zeta.I.InitialProfilePairingEvaluation
public import P.Zeta.I.InitialHybridGramApproximation
public import P.Zeta.I.InitialHybridScaledGramToFunctional

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_b_nu_mixRows_zero (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (E.A • mixRows F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := InitialBound.gram_mixRows_zero_approx (L := L) hH
  obtain ⟨c₂, h₂⟩ := InitialBound.mul_gram_mixRows_zero_le_b (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hEKAddThree : E.withinBounds (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E hBoundsFirst F
  have hb := h₂ E hBoundsSecond F
  have hg := InitialBound.profile_pairing_e_zero_eq F
  obtain ⟨hcR, hZT, -⟩ := hEKAddThree
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [ZeroDensityData2.A]
    exact Real.coe_toNNReal _ (by positivity)
  have hAPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * totalCrossEnergy F.m' (E.weight3 F.v) (F.e 0) := by
    rw [hg]; field_simp
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hZT
  have heMulTPowLeOne : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hcR
    have h2 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
      have hTPowPos : 0 < E.sc.T ^ E.depth6 := by positivity
      calc E.sc.e * E.sc.T ^ E.depth6 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 :=
            mul_le_mul_of_nonneg_right he hTPowPos.le
        _ = 1 := inv_mul_cancel₀ hTPowPos.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have hZETSqLeInv : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have hZPowKPos : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) hZLeT _
    rw [inv_eq_one_div, le_div_iff₀ hZPowKPos]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := heMulTPowLeOne
  have hAETSqLe : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hZETSqLeInv (by linarith)
  have hSubLeGramB : totalCrossEnergy F.m' (E.weight3 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ pairing2 F.B (mixRows F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (totalCrossEnergy F.m' (E.weight3 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * pairing2 F.B (mixRows F 0) := mul_le_mul_of_nonneg_left hSubLeGramB hAPos.le
  rw [hγ]
  nlinarith [hmul, hb, hAETSqLe]

end ZetaTheory.ZeroDensityData2.Auxiliary28

end
