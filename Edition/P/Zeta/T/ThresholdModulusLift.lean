/- Reading edition
Defines a thresholded modulus lift of graded families and proves it preserves controlled
approximation, path approximation and asymptotic monotonicity, and transfers domination to
split truncated and residual weights.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PathApproximationStability
import P.Zeta.C.ControlledApproximationStability
import P.Zeta.A.AsymptoticModulusStability
import P.Zeta.R.RestrictionAndModulusTransferBounds
import P.Zeta.S.SingleCoordinateWeightSeparation
import P.Zeta.S.StackedWeightSeparationEstimate
import P.Zeta.T.ThresholdLiftDescentStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def thresholdLift (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)))

instance instNeZeroSumElim (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def reweightedSumFamily (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _)
    (thresholdLift θ q' y)

private theorem liftModulus_eq_reweight (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) :
    liftModulusFamily θ q' y = reweight θ Prod.snd (comap2 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd a.1 a.2)
      (ModulusTransfer.balanced_residue_add q') y) := rfl

theorem ControlledApprox.thresholdLift (θ : ℝ≥0) {y y' : StructuralData w (∀ α, ZMod (q α))} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (PrimePowerApproximation.thresholdLift θ q' y) (PrimePowerApproximation.thresholdLift θ q' y') e := by
  have h1 : ControlledApprox (liftModulusFamily θ q' y) (liftModulusFamily θ q' y') e := by
    rw [liftModulus_eq_reweight, liftModulus_eq_reweight]
    exact ControlledApprox.reweight θ Prod.snd (ControlledApprox.comap2 _ h)
  exact ControlledApprox.cutOutInWeight θ (ControlledApprox.reweight θ Prod.fst (ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd h1))

theorem pathApprox_thresholdLift {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : StructuralData w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (thresholdLift θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
  have hro : ModulusTransfer.ScaleConditions2 S S₁ δ := ⟨hr.hBase3, hr.hPowMulLe2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hBase3]) (by linarith [hr.hBase3])) hr.lo_le2, hr.hInvLeOne, hr.output⟩
  intro V hV
  obtain ⟨h1, hGeneratedAux, hS, hDeltaNonneg, hinv, hLamBound, -⟩ := hro.exists_generated_comparable
  have hδ := hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hComparableAux := hro.four_mul_pow_six_mul_log_le_half
  have h4 := hro.scaled_quartic_log_le_sixth
  have hS₁ := hr.hBase3
  have hPairNondeg := nondegenerate_comp_balanced (ModulusTransfer.balanced_residue_add (q := q) q') V hV
  have hV1 : Uniform2 fun o => (V o).1 := nondegenerate_comp_balanced fst_isBalanced V hV
  have hV2 : Uniform2 fun o => (V o).2 := nondegenerate_comp_balanced snd_isBalanced V hV
  have hOneLeProdQ := ModulusTransfer.one_le_prod_moduli q
  have hOneLeProdQPrime := ModulusTransfer.one_le_prod_moduli q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have hLogProdQNonneg : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg hOneLeProdQ
  have hLogProdQPrimeNonneg : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg hOneLeProdQPrime
  have hFstLoc : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have hHFstLeSSq : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [Uniform2.H hV1, ModulusTransfer.card_pi_zmod_eq_prod]
    linarith
  have hHSndLeSSq : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [Uniform2.H hV2, ModulusTransfer.card_pi_zmod_eq_prod]
    linarith
  have hLogCardProdLeSSq : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, ModulusTransfer.card_pi_zmod_eq_prod, ModulusTransfer.card_pi_zmod_eq_prod]
    exact hH
  have hLogSOverDeltaNonneg : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaNonneg]; linarith)
  have hThetaNonneg7 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hThetaSNonneg : 0 ≤ (θ : ℝ) * s := mul_nonneg hThetaNonneg7 (by linarith)
  have hThetaSLogNonneg : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg hThetaSNonneg hLogSOverDeltaNonneg
  have hSLogNonneg : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) hLogSOverDeltaNonneg
  have hThetaDeltaNonneg : 0 ≤ (θ : ℝ) * δ := mul_nonneg hThetaNonneg7 hDeltaNonneg.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hDeltaEighthLeOne : δ / 8 ≤ 1 := by linarith
  have hInvSLeDeltaEighth : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) hGeneratedAux) hη
  have hS1PowLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hTwoLeS1 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := ModulusTransfer.approx_add_smul_partition hro (h _ hPairNondeg) hR (by linarith) θ hθ hZ2 hs hs₁ hHSndLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  have hA2 := ModulusTransfer.approx_add_smul_partition hro hA1 (by linarith) (by linarith) 2 hTwoLeS1 hFstLoc hs hs₁ hHFstLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hA2
  have hMainAtTwo := ModulusTransfer.approx_add_smul_partition hro hA2 (by linarith) (by linarith) 2 hTwoLeS1 hZ2 hs hs₁ hHSndLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hMainAtTwo
  have hfix := (reweight 2 Prod.snd (reweight 2 Prod.fst (liftModulusFamily θ q' y))).fix V hV
  have hAuxAtTwo := ModulusTransfer.approx_cut_out_in_weight hro hη hDeltaEighthLeOne hV hfix 2 hTwoLeS1 hs hs₁ hLogCardProdLeSSq hMainAtTwo (by rw [h2]; linarith) (by linarith)
  rw [h2] at hAuxAtTwo
  have hMainAtTheta := ModulusTransfer.approx_add_smul_partition hro hAuxAtTwo (by linarith) (by linarith) θ hθ hFstLoc hs hs₁ hHFstLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  have hFixV := (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y))).fix V hV
  have hAuxAtTheta := ModulusTransfer.approx_cut_out_in_weight hro hη hDeltaEighthLeOne hV hFixV θ hθ hs hs₁ hLogCardProdLeSSq hMainAtTheta (by linarith) (by linarith)
  exact Setup2.PathApproximation.mono _ hAuxAtTheta (by linarith) (by linarith) (by linarith)

theorem asympMonotone_thresholdLift {θ : ℝ≥0} (hθ : θ ≤ 1) {y : StructuralData w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : AsympMonotone y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    AsympMonotone (thresholdLift θ q' y) S (Λ + 20) e := by
  have hCastNeZero : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [ModulusTransfer.card_pi_zmod_eq_prod, Real.log_prod (hCastNeZero q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [ModulusTransfer.card_pi_zmod_eq_prod, Real.log_prod (hCastNeZero q')]
    exact hq'
  have h1 : AsympMonotone (liftModulusFamily θ q' y) S (Λ + 2 * θ) e := by
    rw [liftModulus_eq_reweight]
    exact asympMonotone_reweight θ Prod.snd hc' (asympMonotone_comap _ h)
  have h2 : AsympMonotone (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    asympMonotone_zeroSet 2 (asympMonotone_reweight 2 Prod.snd hc' (asympMonotone_reweight 2 Prod.fst hc h1))
  have h3 := asympMonotone_zeroSet θ (asympMonotone_reweight θ Prod.fst hc h2)
  refine asympMonotone_mono h3 ?_ le_rfl
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem thresholdLift_approx_box : ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → isAdmissible2 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (hLower7 : ∀ α, CellStableFamily w sc (q α) fun m μ => min (a α m μ) θ)
      (upperFamily : ∀ α, CellStableFamily w sc (q' α) fun m μ => a α m μ - θ)
      (residualFamily : ∀ α, CellStableFamily w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, CellApproximationBounds (ζ α)) → (∀ α, CellApproximationBounds (hLower7 α)) → (∀ α, CellApproximationBounds (upperFamily α)) → (∀ α, CellApproximationBounds (residualFamily α)) →
    ∀ (hFamilyLeft : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (hFamilyRight : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (hFamilyAux3 : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, CellApproximationBounds (hFamilyLeft α)) → (∀ α, CellApproximationBounds (hFamilyRight α)) → (∀ α, CellApproximationBounds (hFamilyAux3 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.VanishingWeights sc (Q α) (a α)) ∧ Nonempty (w.VanishingWeights sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.VanishingWeights sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.VanishingWeights sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    ControlledApprox (thresholdLift θ q' (StructuralData.stack fun α => (ζ α).toStructuralData))
      (StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData))
      (thirdOrderTolerance sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hThetaNonneg7 hThetaLeOne hT hσ ζ hLower7 upperFamily residualFamily hζ hZetaSpec hZetaAux hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps hq hQ
    hLogQBound4 hIndexJ hTLeH3 Q₂ _ hQ₂ hLogQTwoLe hTileExists
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ lowDigitSum sc 3 := Real.rpow_nonneg hTNonneg _
  have key := GradedFamilyTransfer.controlled_stack_split_of_coord (w := w) θ (F := fun α => (ζ α).toStructuralData) (G := fun α => (hLower7 α).toStructuralData)
    (H := fun α => (upperFamily α).toStructuralData) (e := fun _ => lowDigitSum sc 3) (fun _ => he0)
    (fun α _ _ hMem => GradedFamilyTransfer.single_coordinate_split_error hThetaNonneg7 hThetaLeOne hT (hQ α) (hLogQBound4 α) (hq α) (hIndexJ α).1.some (hIndexJ α).2.1.some
      (hIndexJ α).2.2.some (hTLeH3 α).1.some (hTLeH3 α).2.1.some (hTLeH3 α).2.2.some (hQ₂ α) (hLogQTwoLe α) (hTileExists α).some
      (hζ α) (hZetaSpec α) (hZetaAux α) (hResidualFamily α) (hFamilyBound4 α) (hFamilyBoundAux α) (hFamilyProps α) hMem)
  have hsq : √(∑ _α : σ, lowDigitSum sc 3 ^ 2) = thirdOrderTolerance sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, thirdOrderTolerance, mul_comm]
  rw [← hsq]
  exact key

theorem dominates_thresholdLift_split {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (hThetaNonneg7 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogQUpper4 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : CellStableFamily w sc (q' α) (fun m μ => p α m μ - θ), CellApproximationBounds ζ)
    (h : UniformStackApproximation sc p y lo U δ) :
    UniformStackApproximation sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (reweightedSumFamily θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 4) := by
  exact DescentStep3.thresholdLift_descent_step hT hσ hU hθ hThetaNonneg7 hq hLogQUpper4 y hex h

end ZetaTheory.PrimePowerApproximation
