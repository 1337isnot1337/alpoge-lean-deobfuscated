/- Reading edition
Shows that the comparison relation for a product action passes to the projected family
whenever the second-coordinate action is bijective in its first argument.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ShiftComparison2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem le_proj_of_snd_action {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {actPair : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => actPair a d) (hsnd : ∀ p d, (act p d).2 = actPair p.2 d)
    {y : StructuralData w (Φ × Γ)} {z : StructuralData w Δ} {δ : ℝ} (h : Le act y z δ) : Le actPair (StructuralData.proj y) z δ := by
  have h₁ := TransferCertificate.le_comap_equiv_left h (Equiv.prodComm Γ Φ)
  have h₂ := TransferCertificate.le_push_left h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : TransferCertificate.ControlledApprox (TransferCertificate.push (TransferCertificate.comap2 (Equiv.prodComm Γ Φ) (TransferCertificate.uniform_fibers_equiv _) y))
      (StructuralData.proj y) 0 := by
    intro A _
    show dist (TransferCertificate.pushY _ A) (StructuralData.hProjNormSq y A) ≤ 0
    unfold TransferCertificate.pushY
    split_ifs with hU
    · have hs : Uniform2 (pair2 hU.choose A) := by
        simpa [pair2] using
          TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [StructuralData.projY_eq y hU.choose A hs]
      have hProdCommEq : (fun o => (Equiv.prodComm Γ Φ) (pair2 A hU.choose o)) = pair2 hU.choose A := by
        funext o
        simp [pair2]
      show dist (stabilizerProj A (y.Y fun o => (Equiv.prodComm Γ Φ) (pair2 A hU.choose o))) _ ≤ 0
      rw [hProdCommEq, dist_self]
    · have hC : ¬ ∃ C : SampleDomain → Φ, Uniform2 (pair2 C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [pair2] using
          TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold StructuralData.hProjNormSq
      rw [dif_neg hC]
      simp
  have h₃ := TransferCertificate.le_of_close_left h₂ hn
  rwa [mul_zero, add_zero] at h₃

end ZetaTheory.Filter.ShiftComparison2
