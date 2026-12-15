/- Reading edition
Uses box estimates to approximate finitely many rational filtration pairs on a common
finite support with controlled rationality parameters, distances, and fixed projection
norms.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.ZeroEstimates.F.FiniteBasicImpliesFinitelySupported

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_supported_rational_pairs {h : LocalExpansionData L} {supportedSet : ℝ} {m0 : ℕ} (hL : BoxEstimates h supportedSet m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hRational : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, norm2 (fixedProj (ℓ i).1) ≤ o ∧ norm2 (fixedProj (ℓ i).2) ≤ o) :
    ∃ (pointPairs : ι → h.W.M.F × h.W.M.F) (I₀ : Finset CoordSlot), ∀ i,
      (SupportedOn I₀ (pointPairs i).1 ∧ SupportedOn I₀ (pointPairs i).2) ∧
      (h.IsRat (pointPairs i).1 (supportedSet * R) (B + supportedSet * R * Real.log (2 * R / δ)) ∧
        h.IsRat (pointPairs i).2 (supportedSet * R) (B + supportedSet * R * Real.log (2 * R / δ))) ∧
      (dist (pointPairs i).1 (ℓ i).1 ≤ supportedSet * o + δ ∧ dist (pointPairs i).2 (ℓ i).2 ≤ supportedSet * o + δ) ∧
      (norm2 (fixedProj (pointPairs i).1) ≤ δ ∧ norm2 (fixedProj (pointPairs i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ supportedSet := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → norm2 (fixedProj y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset CoordSlot), SupportedOn I y' ∧
        h.IsRat y' (supportedSet * R) (B + supportedSet * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ supportedSet * o + δ ∧ norm2 (fixedProj y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.isFiniteBasic.finitely_supported hy.fin
    obtain ⟨y', J, -, hJSpec, hr, hd, hp, -⟩ := hL.hMain23 y R B δ I ∅ hy hI hR hδ hδ1
    have hm : supportedSet * norm2 (fixedProj y) ≤ supportedSet * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, hJSpec, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (hRational i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (hRational i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end ZetaTheory.ScalarExtensionEquiv
