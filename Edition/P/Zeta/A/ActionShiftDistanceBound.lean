/- Reading edition
Bounds the change of combined partition elements when a group-like action shifts the first
variable, using injective transition data and a small density of nontrivial labels.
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

theorem dist_action_shift_le {Γ Δ Θ targetType Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → targetType) (V : Γ → Δ → Ω)
    (b : targetType → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (sample : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (hSmallTermBound : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ sample).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : SampleDomain → Γ) (X : SampleDomain → Δ) (hNondeg19 : Uniform2 fun o => (A o, X o)) :
    dist (partitionValue w.A.toEquivariantModel (fun o => φ (A o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o)))
      (partitionValue w.A.toEquivariantModel (fun o => φ (act (A o) (X o))) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o))) ≤
      2 * hKBound6 τ h := by
  classical
  have hNondegAX : AuxiliaryTheory.PrimeCoordinates.Uniform2 (AuxiliaryTheory.PrimeCoordinates.pair2 A X) := hNondeg19
  have hL : AuxiliaryTheory.PrimeCoordinates.Loc fun o => (A o, X o) := hNondeg19.1
  have hNondegActX : AuxiliaryTheory.PrimeCoordinates.Uniform2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => act (A o) (X o)) X) :=
    AuxiliaryTheory.PrimeCoordinates.Uniform2.shearMatrix hNondegAX fun d => Equiv.ofBijective _ (hact d)
  have hI1 : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hNondegAX).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hNondegActX).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (AuxiliaryTheory.PrimeCoordinates.partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hI1).1,
    ← (AuxiliaryTheory.PrimeCoordinates.partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hI2).1]
  have hLocAX : AuxiliaryTheory.PrimeCoordinates.Loc (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have hLocActX : AuxiliaryTheory.PrimeCoordinates.Loc
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : AuxiliaryTheory.PrimeCoordinates.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (AuxiliaryTheory.PrimeCoordinates.prob fun o => V (A o) (X o) ≠ sample) ≤ τ := by
    have e := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_average_indicator hNondegAX (fun p : Γ × Δ => V p.1 p.2 ≠ sample)
    rw [show (AuxiliaryTheory.PrimeCoordinates.prob fun o => V (A o) (X o) ≠ sample) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) hSmallTermBound ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have hStepAX := ZeroEstimates.conditional_entropy_le_error_sq hLU hLocActX (fun _ => sample) t (fun o => ht _ _) hSmallTermBound hπ hh
  have hStepActX := ZeroEstimates.conditional_entropy_le_error_sq hLU hLocAX (fun _ => sample) t (fun o => ht _ _) hSmallTermBound hπ hh
  have m1 := AuxiliaryTheory.PrimeCoordinates.entropy_le_of_measurable (AuxiliaryTheory.PrimeCoordinates.Loc.pair2 hLU hLocActX)
    (Z' := AuxiliaryTheory.PrimeCoordinates.pair2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [AuxiliaryTheory.PrimeCoordinates.pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have hPairLoc := AuxiliaryTheory.PrimeCoordinates.entropy_le_of_measurable (AuxiliaryTheory.PrimeCoordinates.Loc.pair2 hLU hLocAX)
    (Z' := AuxiliaryTheory.PrimeCoordinates.pair2 (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
      (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [AuxiliaryTheory.PrimeCoordinates.pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have hSqrtNonneg : 0 ≤ hKBound6 τ h := Real.sqrt_nonneg _
  have e1 : √(AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      hKBound6 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hSqrtNonneg)
  have e2 : √(AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))
        (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      AuxiliaryTheory.PrimeCoordinates.H (AuxiliaryTheory.PrimeCoordinates.pair2 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      hKBound6 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hSqrtNonneg)
  have hd := AuxiliaryTheory.PrimeCoordinates.dist_partition_element_le (W := w.A.toEquivariantModel) hLocAX hLocActX
  linarith

end ZetaTheory.BlockIndex3.ActionShift
