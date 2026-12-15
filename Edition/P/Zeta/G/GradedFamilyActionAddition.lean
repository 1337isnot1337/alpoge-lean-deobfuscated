/- Reading edition
Uses box sum rearrangements to combine action inequalities with additive errors and shows
that adding a family on the right preserves the original error bound.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.ActionBoundAddition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem nondegenerate_pair_of_bijective_action2 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ}
    {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) : Uniform2 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact Uniform2.comp h (uniform_fibers_equiv (Equiv.ofBijective _ hg))

private theorem box_add_interchange_of_nondegenerate {A : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) (ξ compositeMap : StructuralData w Γ)
    (y y' : StructuralData w Δ) :
    (ξ.Y A ⊞₂ compositeMap.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (compositeMap.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.1 h
  have hm : (ξ.Y A ⊞₂ compositeMap.Y A).mean2 = 0 := by rw [Filtration2.degree_box, ξ.mean A hA, compositeMap.mean A hA, add_zero]
  exact ((indep_product_formulas (W := w.A.toEquivariantModel) hi (polar_of_firstMoment_eq_zero (ξ.mean A hA)) (polar_of_firstMoment_eq_zero (compositeMap.mean A hA))
    (polar_of_firstMoment_eq_zero hm) (ξ.fix A hA) (compositeMap.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem box_add_assoc_of_nondegenerate {A : SampleDomain → Γ} {X : SampleDomain → Δ} (h : Uniform2 fun o => (A o, X o)) (ξ : StructuralData w Γ)
    (y p : StructuralData w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.1 h
  exact (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hi (polar_of_firstMoment_eq_zero (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem add_le_two_pow {act : Γ → Δ → Γ} {ξ compositeMap : StructuralData w Γ} {y y' : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act compositeMap y' δ') : Le act (add ξ compositeMap) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X hAIdentity => ?_⟩
  have hAXNondeg2 := nondegenerate_pair_of_bijective_action2 h.1 hAIdentity
  show dist ((ξ.Y A ⊞₂ compositeMap.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ compositeMap.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [box_add_interchange_of_nondegenerate hAIdentity, box_add_interchange_of_nondegenerate hAXNondeg2]
  exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (h.2 A X hAIdentity) (h'.2 A X hAIdentity))

theorem le_add_right2 {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : StructuralData w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X hAIdentity => ?_⟩
  have hAXNondeg2 := nondegenerate_pair_of_bijective_action2 h.1 hAIdentity
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [box_add_assoc_of_nondegenerate hAIdentity, box_add_assoc_of_nondegenerate hAXNondeg2]
  have h1 := dist_box_eq_of_compatible (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X hAIdentity)

end ZetaTheory.TransferCertificate.ActionBoundAddition
