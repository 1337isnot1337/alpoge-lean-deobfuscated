/- Reading edition
Bounds the distance between combined partition elements before and after a bijective
action shifts the first variable. The pair input is uniform. The transition labels differ
from a distinguished label with proportion at most τ, and the bound is twice the square
root error term. Names to read with care: the `BlockIndex3` namespace holds no block
index, and `hKBound6` is the square root error bound, not a sixth bound.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.P.PredictionErrorAndPartitionDistance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ActionShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem dist_action_shift_le {Γ Δ Θ transitionLabelType Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → transitionLabelType) (V : Γ → Δ → Ω)
    (b : transitionLabelType → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (distinguishedLabel : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (hTauNonneg : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ distinguishedLabel).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : SampleDomain → Γ) (X : SampleDomain → Δ) (hUniformPair : Uniform2 fun o => (A o, X o)) :
    dist (partitionValue w.A.toEquivariantModel (fun o => φ (A o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o)))
      (partitionValue w.A.toEquivariantModel (fun o => φ (act (A o) (X o))) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o))) ≤
      2 * hKBound6 τ h := by
  classical
  have hUniformAX : AuxiliaryTheory.PrimeCoordinates.Uniform2 (AuxiliaryTheory.PrimeCoordinates.pair2 A X) := hUniformPair
  have hL : AuxiliaryTheory.PrimeCoordinates.Loc fun o => (A o, X o) := hUniformPair.1
  have hUniformActX : AuxiliaryTheory.PrimeCoordinates.Uniform2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => act (A o) (X o)) X) :=
    AuxiliaryTheory.PrimeCoordinates.Uniform2.shearMatrix hUniformAX fun d => Equiv.ofBijective _ (hact d)
  have hI1 : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hUniformAX).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hUniformActX).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (AuxiliaryTheory.PrimeCoordinates.partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hI1).1,
    ← (AuxiliaryTheory.PrimeCoordinates.partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hI2).1]
  have hLocAX : AuxiliaryTheory.PrimeCoordinates.Loc (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have hLocActX : AuxiliaryTheory.PrimeCoordinates.Loc
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : AuxiliaryTheory.PrimeCoordinates.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (AuxiliaryTheory.PrimeCoordinates.prob fun o => V (A o) (X o) ≠ distinguishedLabel) ≤ τ := by
    have e := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_average_indicator hUniformAX (fun p : Γ × Δ => V p.1 p.2 ≠ distinguishedLabel)
    rw [show (AuxiliaryTheory.PrimeCoordinates.prob fun o => V (A o) (X o) ≠ distinguishedLabel) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) hTauNonneg ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have hEntropyActX := ZeroEstimates.conditional_entropy_le_error_sq hLU hLocActX (fun _ => distinguishedLabel) t (fun o => ht _ _) hTauNonneg hπ hh
  have hEntropyAX := ZeroEstimates.conditional_entropy_le_error_sq hLU hLocAX (fun _ => distinguishedLabel) t (fun o => ht _ _) hTauNonneg hπ hh
  have m1 := AuxiliaryTheory.PrimeCoordinates.entropy_le_of_measurable (AuxiliaryTheory.PrimeCoordinates.Loc.pair2 hLU hLocActX)
    (Z' := AuxiliaryTheory.PrimeCoordinates.pair2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [AuxiliaryTheory.PrimeCoordinates.pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have hEntropyPairAX := AuxiliaryTheory.PrimeCoordinates.entropy_le_of_measurable (AuxiliaryTheory.PrimeCoordinates.Loc.pair2 hLU hLocAX)
    (Z' := AuxiliaryTheory.PrimeCoordinates.pair2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [AuxiliaryTheory.PrimeCoordinates.pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have hKBoundNonneg : 0 ≤ hKBound6 τ h := Real.sqrt_nonneg _
  have e1 : √(AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      hKBound6 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have e2 : √(AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      hKBound6 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have hd := AuxiliaryTheory.PrimeCoordinates.dist_partition_element_le (W := w.A.toEquivariantModel) hLocAX hLocActX
  linarith

end ZetaTheory.BlockIndex3.ActionShift
