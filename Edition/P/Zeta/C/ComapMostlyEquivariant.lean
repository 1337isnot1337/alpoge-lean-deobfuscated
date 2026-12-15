/- Reading edition
Transfers a comparison between families along balanced maps, with extra error e plus Λ
times the approximation error at τ, when the maps intertwine the actions except with
probability at most τ.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.OffsetEmbeddingComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem is_balanced_map_of_bijective_left {Γ₀ Shift2 : Type} [Fintype Γ₀] [Fintype Shift2] {f : Γ₀ → Shift2 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : isBalancedMap (fun p : Γ₀ × Shift2 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × Shift2 // f p.1 p.2 = c} ≃ Shift2 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_comap_of_mostly_equivariant {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : AsympMonotone ξ S Λ e) (hTauNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : isBalancedMap g₁) (g₂ : Δ' → Δ) (hg₂ : isBalancedMap g₂)
    (hBij2 : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : SampleDomain → Γ') (R : SampleDomain → Δ'), Uniform2 (fun o => (P o, R o)) →
      Uniform2 (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : SampleDomain → Γ') (R : SampleDomain → Δ'), Uniform2 (fun o => (P o, R o)) →
      prob (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (comap2 g₁ hg₁ ξ) (comap2 g₂ hg₂ y) (δ + e + Λ * hKBound6 τ S) := by
  refine ⟨hBij2, fun P R hPR => ?_⟩
  have hUPR := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) hUPR
  have hX1 : Uniform2 fun o => act (g₁ (P o)) (g₂ (R o)) :=
    nondegenerate_comp_balanced (is_balanced_map_of_bijective_left h.1) (fun o => (g₁ (P o), g₂ (R o))) hUPR
  have hX2 : Uniform2 fun o => g₁ (act' (P o) (R o)) :=
    nondegenerate_comp_balanced hg₁ _ (nondegenerate_comp_balanced (is_balanced_map_of_bijective_left hBij2) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ hTauNonneg hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * hKBound6 τ S
  have h3 := MetricCone.dist_box_eq_of_compatible (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end ZetaTheory.GradedFlag.OffsetEmbeddingComparison
