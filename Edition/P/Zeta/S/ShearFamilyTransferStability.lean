/- Reading edition
Proves an inverse-power distance bound between the transferred family gathers of an
original jointly nondegenerate family and its sheared family for a uniform stable profile.
-/

module

public import P.Zeta.R.ResidueFamilyShearTransform
public import P.Zeta.S.StepwiseShiftCarryBound
public import P.Zeta.S.StepwiseShiftDistanceBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ShearStability
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.ShearTransform

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_transfer_shearFamily_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : GaloisWeightFamily L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m s (q i)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s → (∀ i, E.AdmissibleModulus m r (q i)) → E.jointlyNondegenerate V →
      dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q (shearFamily2 E V))) (E.S.reduce2 (E.combinedOutput (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ hMemAll _ hQCondition hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hc1 : 1 ≤ E.depth6 := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hZc
  have hZPowSuccLeT : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ hOneLeZ (by omega)) hZc
  have hTwiceOptionCardLeT : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos hZPos κ
      nlinarith [E.hundred_le]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have hDeltaNonneg : 0 ≤ δ := mul_nonneg E.sc.tPowInvPos.le (by positivity)
  have hDistBound : ∀ S : Finset μ, dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q (StepwiseShift.partialShift3 E S V)))
      (E.S.reduce2 (E.combinedOutput (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : StepwiseShift.partialShift3 E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [StepwiseShift.partialShift3]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := StepwiseShift.dist_partial_shift_insert_le E V hc1 hnone hsome hTwiceOptionCardLeT hMemAll hQCondition hV S j hj
        (StepwiseShift.prob_shift_galois_lift_ne_le E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.reduce2 (E.combinedOutput (fun _ => s) q (StepwiseShift.partialShift3 E (insert j S) V)))
        (E.S.reduce2 (E.combinedOutput (fun _ => s) q (StepwiseShift.partialShift3 E S V))) (E.S.reduce2 (E.combinedOutput (fun _ => s) q V))]
  have hss : StepwiseShift.partialShift3 E Finset.univ V = shearFamily2 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [StepwiseShift.partialShift3, shearFamily2]
  have hfin := hDistBound Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have hUnivCardLeOptionCard : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have hUnivCardLeZPow : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast hUnivCardLeOptionCard) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hcR))
  have hZPowMulTSqLeTPow : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZPos.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ hOneLeT (by omega)
  have hZPowAddPos : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos hZPos _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left hZPowMulTSqLeTPow (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ hZPowAddPos.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul hUnivCardLeZPow hδ1 hDeltaNonneg (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]

end ZetaTheory.ZeroDensityData2.ShearStability

end
