/- Reading edition
Proves that an asymptotically monotone tensor valuation extends to a disjoint sum of
labels so that its values are bounded by a convex combination of pulled-back valuations.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionValuationCriterion
import P.Auxiliary.M.MonotoneFunctionalExistencePart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : TensorValuation P} {O : GrowthClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem TensorValuation.exists_asympMonotone_extension {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : GrowthClass)
    (hF : F.AsympMonotone O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.AsympMonotone O ∧ G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := FirstMomentExtension.exists_asymp_extension_empty F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : FirstMomentExtension.FirstMomentExtensionClass w fun H => H.AsympMonotone O :=
      ⟨fun f h => h.comap2 f,
        fun F' σ' hF' => ExtensionClass.ComparisonData.exists_finite_firstMoment_extension ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.exists_extension_preserving_asymp F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end AuxiliaryTheory
