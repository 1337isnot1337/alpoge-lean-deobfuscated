/- Reading edition
Profile scale hypotheses and wide scale approximation bounds are preserved when the exponent
parameters `c` and `C` are lowered. The first lemma assumes `0 ≤ x` and `1 ≤ sc.T`. The second
assumes `0 ≤ x` and lowers both `C` and `c`. Block approximation data are transported when `D`,
`R`, `o`, `ν`, `lo`, `δ`, `Λ`, and `e` increase and `U` decreases, with `δ₁` replaced by a
larger `spread`. The transported data have the same `y`.

Warnings: `logTwoSteps` is a natural number parameter. No logarithm is stated for it in this
module. `scale9` is a structure field holding the profile scale hypotheses.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

theorem scale_data_mono {ce c c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h)
    (hx : 0 ≤ x) (hOneLeT : 1 ≤ sc.T) (hc : c' ≤ c) : ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h := by
  have hOneLeTPow : 1 ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hOneLeH : 1 ≤ h := hOneLeTPow.trans hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeG : 1 ≤ sc.G := (one_le_pow₀ hOneLeHT).trans hS.scaleCondition
  have hTPos : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT
  refine { hS with hundred_le_T := ?_, hPowLeH := ?_, lamLower := ?_, lambdaLe := ?_, thin := ?_, scaleCondition := ?_, lambdaLower := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans hOneLeT
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.hundred_le_T
  · exact (pow_le_pow_right₀ hOneLeT hc).trans hS.hPowLeH
  · exact (pow_le_pow_right₀ hOneLeHT hc).trans hS.lamLower
  · exact (pow_le_pow_right₀ hOneLeHT hc).trans hS.lambdaLe
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos hTPos c') (pow_le_pow_right₀ hOneLeT hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ hOneLeHT hc).trans hS.scaleCondition
  · exact (pow_le_pow_right₀ hOneLeG hc).trans hS.lambdaLower

theorem WideScaleApproximationBounds.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h η ε Θ : ℝ} {m κ kl logTwoSteps N R : ℕ}
    (hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    WideScaleApproximationBounds ce C' c' B x sc h η ε Θ m κ kl logTwoSteps N R := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hOneLeT : 1 ≤ sc.T := (one_le_pow₀ hOneLeTheta).trans hS.hThetaPowBound
  have hTPos : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT
  obtain ⟨hWidthBound, hWideCondition, hTPowLeBeta, hScaleLe, hAddBound, hWidth, hWidthAux, hWideFinal⟩ := hS.wide
  have hOneLeBeta : 1 ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hκ : 1 ≤ κ := by
    rw [hS.hKeyEq]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have hOneLeKappaM : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have hCPrimeRealLeC : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      scale9 := scale_data_mono hS.scale9 hx hOneLeT hc
      wide := ?_
      hInput3 := ?_
      hThetaPowBound := ?_
      hThetaLower3 := ?_
      alphaSizeBound := ?_
      radiusLower := ?_ }
  · refine ⟨hWidthBound, hWideCondition, (pow_le_pow_right₀ hOneLeT hc).trans hTPowLeBeta, (pow_le_pow_right₀ hOneLeBetaT hc).trans hScaleLe,
      (pow_le_pow_right₀ hOneLeBetaT hc).trans hAddBound, hWidth, ?_, hWideFinal⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos hTPos c') (pow_le_pow_right₀ hOneLeT hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hWidthAux P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ hOneLeBetaT hc).trans hS.hInput3
  · exact (pow_le_pow_right₀ hOneLeTheta hc).trans hS.hThetaPowBound
  · exact hCPrimeRealLeC.trans hS.hThetaLower3
  · refine le_trans ?_ hS.alphaSizeBound
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ hOneLeKappaM hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hc
    gcongr
  · refine le_trans ?_ hS.radiusLower
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTheta hC) (NNReal.coe_nonneg _)

variable {w : ZeroEstimates.Setup2}

theorem BlockApproximationData.mono {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' spread Λ' e' : ℝ}
    (I : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ spread)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D' R' o' ν' lo' U' δ' spread S Λ' e', I'.y = I.y := by
  refine
    ⟨{ scaleBound2 := I.scaleBound2
       depthBound := I.depthBound
       componentBound := I.componentBound
       joinBound := I.joinBound
       y := I.y
       rat := TransferCertificate.pathApprox_mono I.rat hR hD ho
       norm_le_of_boundedBy := I.norm_le_of_boundedBy.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => TransferCertificate.le_mono_error2 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := TransferCertificate.asympMonotone_mono I.mod hΛ he
       qBound2 := I.qBound2 }, rfl⟩
  intro Q _ hQ hQBounds J
  exact TransferCertificate.le_mono_error2 (I.abv Q hQ (fun α => ⟨hlo.trans (hQBounds α).1, (hQBounds α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ZetaTheory.Base
