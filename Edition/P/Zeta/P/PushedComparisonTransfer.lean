/- Reading edition
Shows the comparison between two graded families transfers to their pushes, with error
increased by monotonicity, approximation and level-sum terms under modulus size
hypotheses.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.CombinedOffsetMismatchBound
public import P.Zeta.C.ComapMostlyEquivariant
public import P.Zeta.O.OffsetEmbeddingComparison
public import P.Zeta.A.AddLiftFrameBalance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem pushed_le_of_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : StructuralData w (∀ α, ZMod (Q α))) (Y : StructuralData w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le liftAdd ξ Y δ) (hξ : AsympMonotone ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogBound28 : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le liftAdd (pushNodeFamily Q' v ρ₀ ξ) (pushNodeFamily q' v ρ₀ Y)
      (δ + e + Λ * hKBound6 (sc.T ^ (-3 : ℝ)) S + PrimePowerApproximation.lowDigitSum sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => liftAdd x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [liftAdd] using h1
    · funext α
      simp [liftAdd]
  have hResiduePair : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (liftAdd p.1 d.1, liftAdd p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have hOneLeT : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans hScaled8.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hA := OffsetEmbeddingComparison.le_comap_of_mostly_equivariant h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => addLift p.2 (transformRows v (lift p.1)))
    (OffsetEmbeddingComparison.isBalanced_addLift_frame v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => addLift p.2 (transformRows v (lift p.1)))
    (OffsetEmbeddingComparison.isBalanced_addLift_frame v) hResiduePair
    (fun P R hPR => OffsetEmbeddingComparison.nondegenerate_addLift_frame_pair v P R hPR)
    (fun P R hPR => OffsetEmbeddingComparison.combined_offset_mismatch_prob_le hScaled8 v hWitness hQ' hq hnm P R hPR)
  have hB := OffsetEmbeddingComparison.paired_family_offset_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := add_le_two_pow hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (liftAdd p.1 d.1, liftAdd p.2 d.2))
      (pairedFamily (q' := Q') v ρ₀ ξ) (pairedFamily (q' := q') v ρ₀ Y)
      (δ + e + Λ * hKBound6 (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X hAX => ?_⟩
    have h2 := hAB.2 A X hAX
    simpa only [add, StructuralData.addFamily, comap2, StructuralData.comap2, topPath, pairedFamily, pushedEval, MetricCone.zero_box] using h2
  have hP := le_push_both (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  exact le_mono_error2 hP (by linarith)

end ZetaTheory.GradedFlag
