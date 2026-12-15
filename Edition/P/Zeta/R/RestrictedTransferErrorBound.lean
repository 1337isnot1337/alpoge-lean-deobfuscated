/- Reading edition
Defines a transfer error expression in √G, √M and approximation error, then proves
existence of a state whose output restricts the input and dominates the valuation with
slightly weakened parameters.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.R.RestrictedDistanceAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def transferErrorBound (sc : InfiniteDepthScaling) (G M scaledRoot δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + PrimePowerApproximation.thirdOrderTolerance sc) * Real.sqrt M + e₀ + Λ * hKBound6 (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + PrimePowerApproximation.thirdOrderTolerance sc) * M * scaledRoot

theorem exists_restricted_dominating_state : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → WeightSystem} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ auxScale S₁ deltaR scaledRoot s : ℝ} (v : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ scaledRoot → scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ scaledRoot ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    HasUniformPathApproximation v R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) v lo U δ →
    (∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₂ α) (boundedStepFamily h η P α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd v (StructuralData.stack fun α => (ζ α).toStructuralData) (δ' * Real.sqrt (Fintype.card σ))) →
    AsympMonotone v S Λ e₀ →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / deltaR)) + 2 ≤ S₁ → D ≤ auxScale / 10 ^ 9 →
    ∃ st : HasLocalProductExpansion w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log auxScale) (R + 20 * s * (1 + Real.log (s / deltaR)) + 2)
        (o + 5 * deltaR)
        (Real.sqrt (transferErrorBound sc (∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α)) (Fintype.card σ) scaledRoot δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = restrict2 1 q'' v ∧
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) st.y lo (U - 10 * Real.log sc.T) (δ + PrimePowerApproximation.thirdOrderTolerance sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ auxScale S₁ deltaR scaledRoot s v hT _hc hSup hAux
    hσ hOneLeScale5 hNormLe19 hgp hU hLogQAddLeU hPowScaleLe hQTwoLeQ hLogSumLe7 hQ hQl hwAux7 hApproximation2 hNormYLe3 hle hLiftComparison hParams17 hs1 hsS hH hRS hDLe2
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hOneLeTFour : 1 ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hLogMono : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le hOneLeTFour) hab)
  have hLogQTwoBound : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := hLogMono (q₂ α) (q α) (hQTwoLeQ α)
    linarith [hLogQAddLeU α]
  have hLogQDoublePrimeLe : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (hLogMono (q'' α) (q₂ α) (hPowScaleLe α)) (hLogQTwoBound α)
  have hZcLeLogQTwo : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (hLogSumLe7 α) (hLogMono (q'' α) (q₂ α) (hPowScaleLe α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : CellStableFamily w sc r (boundedStepFamily h η P α), PrimePowerApproximation.CellApproximationBounds ζ := fun α r _ h1 h2 =>
    (hSup (P α) (hAux α)).2 r h1 h2
  choose models hvBound3 using fun α => hcell α (q₂ α) (hZcLeLogQTwo α) (hLogQTwoBound α)
  choose gradedFamilies2 hFamilyCondition5 using fun α => hcell α (q'' α) (hLogSumLe7 α) (hLogQDoublePrimeLe α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (boundedStepFamily h η P α)) ∧ Nonempty (w.VanishingWeights sc (Q α) (boundedStepFamily h η P α)) :=
    fun Q _ _ hQBounds α =>
      ⟨(hSup (P α) (hAux α)).1 (Q α) (hQBounds α).1 (hQBounds α).2, (hSup (P α) (hAux α)).1 (Q α) (hQBounds α).1 (hQBounds α).2⟩
  obtain ⟨approxPoint3, hdist⟩ := PrimePowerApproximation.restrict_dist_sq_bound hT hσ hOneLeScale5 hNormLe19 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := boundedStepFamily h η P) (p' := boundedStepFamily h η P) hgp hgp hU hLogQAddLeU hPowScaleLe hQTwoLeQ hQ hQl hex v hApproximation2 hNormYLe3 hvBound3
    (hle models hvBound3) hLiftComparison hFamilyCondition5
  have hSOnePos : 0 < S₁ := lt_of_lt_of_le (by norm_num) hParams17.hBase3
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (one_div_pos.2 hSOnePos) hParams17.lo_le2
  have hLogNonneg : 0 ≤ Real.log (s / deltaR) :=
    Real.log_nonneg ((one_le_div hDeltaRPos).2 (le_trans hParams17.hInvLeOne hs1))
  have hRLeSOne : R ≤ S₁ := by nlinarith
  have hTransfer := TransferCertificate.pathApprox_restrictModulus hParams17 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH hRLeSOne
    (by simpa using hRS) hDLe2 hwAux7
  refine ⟨{ ζ := gradedFamilies2, good := hFamilyCondition5, y := restrict2 1 q'' v, rat := ?_, controlled_approx_of_same_point := ?_ }, rfl, approxPoint3⟩
  · convert hTransfer using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have hCostNonneg : 0 ≤ transferErrorBound sc (∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α)) (Fintype.card σ) scaledRoot δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg hCostNonneg hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end ZetaTheory.SieveParams
