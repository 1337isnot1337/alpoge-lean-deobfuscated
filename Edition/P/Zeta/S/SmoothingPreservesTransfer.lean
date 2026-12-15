/- Reading edition
Proves that applying the same smoothing parameter to both graded families preserves the Le
transfer relation with unchanged error, using that bijective shear actions keep pairs
nondegenerate.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.CutOutCompatibilityLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.SmoothingLemmas

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem nondegenerate_pair_of_bijective_action4 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) :
    Uniform2 fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact Locality.nondegenerate_comp_equiv h (Equiv.ofBijective _ hf)

theorem le_smoothing {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (cutOutInWeight θ ξ) (cutOutInWeight θ y) δ := by
  refine ⟨h.1, fun A X hAX => ?_⟩
  have hAXNondeg := nondegenerate_pair_of_bijective_action4 h.1 hAX
  have e1 := TransferCertificate.cutOut_add_of_nondegenerate_pair θ ξ y A X hAX
  have e2 := TransferCertificate.cutOut_add_of_nondegenerate_pair θ ξ y (fun o => act (A o) (X o)) X hAXNondeg
  have hFixed := (StructuralData.pair_fixed ξ y _ hAX).fixed_by_finite_coord_stabilizer hAX.1
  have hFixedNondeg := (StructuralData.pair_fixed ξ y _ hAXNondeg).fixed_by_finite_coord_stabilizer hAXNondeg.1
  show dist (cut2 w.A.toEquivariantModel θ (ξ.Y A) ⊞₂ cut2 w.A.toEquivariantModel θ (y.Y X))
      (cut2 w.A.toEquivariantModel θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ cut2 w.A.toEquivariantModel θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (dist_weight_cut_le hFixed hFixedNondeg θ).trans (h.2 A X hAX)

end ZetaTheory.TransferCertificate.SmoothingLemmas
