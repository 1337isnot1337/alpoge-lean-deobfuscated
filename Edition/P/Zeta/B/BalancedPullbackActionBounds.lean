/- Reading edition
Transfers action inequalities through balanced maps intertwining the actions and
establishes a zero error bound for reweighting by an invariant function.
-/

module

public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.BalancedActionPullback

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem balanced_prod_map_id {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : isBalancedMap f) : isBalancedMap (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem le_comap_of_equivariant {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : isBalancedMap f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (comap2 f hf ξ) y δ := by
  refine ⟨hbij, fun A X hNondeg => ?_⟩
  have hU : Uniform2 fun o => (f (A o), X o) := Uniform2.comp hNondeg (balanced_prod_map_id (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem le_reweight_top_of_invariant {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (reweight ρ φ (topPath : StructuralData w Γ)) (topPath : StructuralData w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (reweight ρ φ (topPath : StructuralData w Γ)).Y (fun o => act (A o) (X o)) = (reweight ρ φ (topPath : StructuralData w Γ)).Y A := by
    show (topPath : StructuralData w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o => φ (act (A o) (X o))) =
      (topPath : StructuralData w Γ).Y A ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end ZetaTheory.TransferCertificate.BalancedActionPullback
