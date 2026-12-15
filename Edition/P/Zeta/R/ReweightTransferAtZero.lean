/- Reading edition
Shows that reweighting the top paths of two graded families by compatible labelings gives
the Le relation at error zero when the action is intertwined by injective label maps.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.ReweightLemmas

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem le_reweight_zero {Θ targetType : Type} [Fintype Θ] [Fintype targetType] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → targetType)
    (b : targetType → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (reweight ρ φ (topPath : StructuralData w Γ)) (reweight ρ ψ (topPath : StructuralData w Δ)) 0 := by
  refine ⟨hact, fun A X hAX => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have hActXPairNondeg : Uniform2 (pair2 (fun o => act (A o) (X o)) X) :=
    Uniform2.comp hAX (uniform_fibers_equiv (Equiv.ofBijective _ hg))
  have hI : Indep A X := (nondegenerate_pair_iff.1 hAX).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (nondegenerate_pair_iff.1 hActXPairNondeg).2.2
  have hPhiPsiIndep : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : partitionValue w.A.toEquivariantModel (pair2 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      partitionValue w.A.toEquivariantModel (pair2 (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [pair2, hφ, h1, h2]
    · simp only [pair2, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : partitionValue w.A.toEquivariantModel (fun o => φ (act (A o) (X o))) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o)) =
      partitionValue w.A.toEquivariantModel (fun o => φ (A o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o)) := by
    rw [← (partitionElement_pair_of_indep hPhiPsiIndep).1, ← (partitionElement_pair_of_indep hJ').1, hC]
  simp only [reweight, topPath, MetricCone.zero_box]
  rw [← MetricCone.smul_box, ← MetricCone.smul_box, key, dist_self]

end ZetaTheory.TransferCertificate.ReweightLemmas
