/- Reading edition
Establishes an asymptotic squared-norm upper bound for the scaled gathered weight of a
uniform fixed-site profile in terms of the profile sum of squares and an inverse-power
error term.
-/

module

public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.G.GatheredProfileGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ProfileQuadraticForm

theorem norm_sq_fixedSiteProfile_gather_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → IsAdmissibleExtension E.w E.sc m q → Uniform2 X →
      norm2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) ^ 2 ≤
        E.bandWidth * (E.siteImage.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm hMoment hmn hσ hSigmaAux hr hq hX
  have hSigmaNonneg : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : GaloisWeightFamily.On2 E.g m (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) :=
    bounded_profile_on_weight2 E (fun τ j k => fixed_site_profile_le_one E r (fun _ _ k => hSigmaAux k) τ j k)
      (fun τ j k => fixed_site_profile_succ_le E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => fixed_site_profile_eq_zero_of_le E _ (le_trans hrm hk) τ j)
  have hWeightShiftChain : ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.width_params_exist, E.hAdmit, hon⟩
  have hcR : k + 5 ≤ E.depth6 := hE.1
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) (by omega) hWeightShiftChain hWeightShiftChain hq hX
  rw [MetricCone.inner_self] at h1
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega : k + 5 ≠ 0)) hE.2.1
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hTPos _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos hTPos 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos hZPos _) (pow_le_pow_left₀ hZPos.le hZT _)
  have hy2 : norm2 (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) ^ 2 ≤
      totalCrossEnergy m (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have hSigmaProfileAux := fixedSiteProfile_quadratic_eq E (fun _ => σ) hrm (fun _ j => hSigmaNonneg j) (fun _ j => hSigmaAux j)
  rw [Finset.sum_const, nsmul_eq_mul] at hSigmaProfileAux
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold ZeroDensityData2.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.betaPos.le hZPos.le)
  have hZSqMulInvPow : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos hZPos 2).ne', one_mul]
  rw [MetricCone.normOf_smul, mul_pow]
  calc (E.A : ℝ) ^ 2 * norm2 (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (totalCrossEnergy m (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.bandWidth * (E.siteImage.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, hSigmaProfileAux, ← hZSqMulInvPow, hA]
        ring

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end
