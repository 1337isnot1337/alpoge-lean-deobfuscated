/- Reading edition
Shows nondegeneracy of paired maps survives composition and swapping, that comparison
relations transfer along reindexings, and that comparison with a state persists after the
mixed-modulus merge.
-/

module

public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CoordinateMerge

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.SieveParams.DigitMap

private theorem nondegenerate_pair_comp {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : SampleDomain → Γ}
    {X : SampleDomain → Δ'} (f : Δ' → Δ) (h : Uniform2 (pair2 A X)) (hf : Uniform2 fun o => f (X o)) :
    Uniform2 (pair2 A fun o => f (X o)) := by
  rw [nondegenerate_pair_iff] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem nondegenerate_pair_swap2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : SampleDomain → Γ} {B : SampleDomain → Δ}
    (h : Uniform2 (pair2 A B)) : Uniform2 (pair2 B A) := by
  rw [nondegenerate_pair_iff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem le_comp_of_nondegenerate {w : Setup2} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : SampleDomain → Δ', Uniform2 X → Uniform2 fun o => f (X o)) (y' : StructuralData w Δ')
    (hy : ∀ X : SampleDomain → Δ', Uniform2 X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X hPairNondeg => ?_⟩
  have hX : Uniform2 X := (nondegenerate_pair_iff.mp hPairNondeg).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (nondegenerate_pair_comp f hPairNondeg (hf X hX))

private theorem proj_eq_push_prodComm {w : Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : StructuralData w (Γ × Δ))
    (X : SampleDomain → Δ) :
    (StructuralData.proj y).Y X = (push (TransferCertificate.comap2 (Equiv.prodComm Δ Γ) (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv _) y)).Y X := by
  by_cases hU : ∃ U : SampleDomain → Γ, Uniform2 (pair2 X U)
  · rw [StructuralData.proj_Y_eq y hU.choose X (nondegenerate_pair_swap2 hU.choose_spec)]
    show _ = pushY _ X
    unfold pushY
    rw [dite_eq_left hU]
    rfl
  · show StructuralData.hProjNormSq y X = pushY _ X
    unfold StructuralData.hProjNormSq pushY
    have hC : ¬∃ C : SampleDomain → Γ, Uniform2 (pair2 C X) := fun ⟨C, hC⟩ => hU ⟨C, nondegenerate_pair_swap2 hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem le_merged_of_le {w : Setup2} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (degreeVec : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (degreeVec α)] (y : StructuralData w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : StructuralData w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le addLeftCoordinates ξ y δ) :
    Le addLeftCoordinates ξ (mixedLift N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ rightSummands σ₁ σ₀ := by
    intro k; simp [rightSummands]
  have key : ∀ (C : ChosenDigits N (rightSummands σ₁ σ₀) q degreeVec) (K : SplitCoords N (rightSummands σ₁ σ₀) q (mixedModuli q q'))
      (k : σ₁ × Fin N), assembleResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold assembleResidues
    rw [dite_eq_right (hk k)]
  have h1 := le_comp_of_nondegenerate h (assembleResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec)
    (nondegenerate_assembleResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec)
    (y.comap2 (assembleResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec) (nondegenerate_assembleResidues N _ q _ degreeVec)) (fun _ _ => rfl)
  have h2 := le_add_right2 h1 ((StructuralData.scaledPartitionFamily (Γ := ChosenDigits N (rightSummands σ₁ σ₀) q degreeVec) ρ).comap2 Prod.fst
    (nondegenerate_fst N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec))
  have h3 := le_comap_right h2 (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv
    (Equiv.prodComm (SplitCoords N (rightSummands σ₁ σ₀) q (mixedModuli q q')) (ChosenDigits N (rightSummands σ₁ σ₀) q degreeVec)))
  have h4 := le_push_right
    (actPair := fun (a : ∀ k, ZMod (Q k)) (K : SplitCoords N (rightSummands σ₁ σ₀) q (mixedModuli q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [addLeftCoordinates, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := le_comp_of_nondegenerate h4 (splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q'))
    (nondegenerate_splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q')) (mixedLift N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y ρ)
    (fun X _ => proj_eq_push_prodComm _ _)
  convert h5 using 1
  funext a d k
  simp only [addLeftCoordinates, splitResidues]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [chosenModulus, rightSummands] using hl

end ZetaTheory.SieveParams.CoordinateMerge
