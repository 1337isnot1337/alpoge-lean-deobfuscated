/- Reading edition
Proves that an action-shift bound on the right factor of a box product of graded families
lifts with the same error to the product action acting on the second coordinate.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionCloseness
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightThresholdSplit

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem le_box_right_action {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : StructuralData w Γ₁) {R : StructuralData w Γ₂} {y : StructuralData w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (StructuralData.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (comap2 Prod.fst (fst_isBalanced (Φ := Γ₂)) L) (topPath : StructuralData w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [comap2, StructuralData.comap2, topPath]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (comap2 Prod.snd (snd_isBalanced (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X hAX => ?_⟩
    have hu : Uniform2 fun o => ((A o).2, X o) :=
      nondegenerate_comp_balanced (snd_isBalanced (Φ := Γ₁)) _
        (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ hAX)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := le_of_close_right (add_le_two_pow h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, StructuralData.addFamily, topPath])
  exact le_mono_error2 h2 (by simp)

end ZetaTheory.SieveParams.WeightThresholdSplit
