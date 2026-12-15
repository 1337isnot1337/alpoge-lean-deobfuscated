/- Reading edition
Proves step cancellation for signed expansions is preserved by zero, folded box sums and
finite box sums, with vanishing Gram pairings, and applies this to combined block
approximants.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cancels_on_steps_zero (w : Setup2 L) (B : SignedDigitExpansion) : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) 0 := by
  rw [(top_neg_isOpposite w.toLocalExpansionData B).compatible_iff_inner_add_eq_zero]; simp

theorem cancels_on_steps_foldr (w : Setup2 L) (B : SignedDigitExpansion) (l : List w.W.M.F)
    (h : ∀ x ∈ l, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) x) :
    Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using cancels_on_steps_zero w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact cancelsOnSteps_add w.toLocalExpansionData B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem cancels_on_steps_box_sum (w : Setup2 L) (B : SignedDigitExpansion) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (u i)) : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (coneSum s u) := by
  unfold coneSum
  exact cancels_on_steps_foldr w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem gram_foldr_eq_zero (w : Setup2 L) (B : SignedDigitExpansion) (l : List w.W.M.F)
    (h : ∀ x ∈ l, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) x) (h0 : ∀ x ∈ l, pairing2 (B.neg2 w.W) x = 0) :
    pairing2 (B.neg2 w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have hSymm := (top_neg_isOpposite w.toLocalExpansionData B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := cancels_on_steps_foldr w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [hSymm.inner_box_of_compatible (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem gram_box_sum_eq_zero (w : Setup2 L) (B : SignedDigitExpansion) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (u i)) (h0 : ∀ i, pairing2 (B.neg2 w.W) (u i) = 0) :
    pairing2 (B.neg2 w.W) (coneSum s u) = 0 := by
  unfold coneSum
  refine gram_foldr_eq_zero w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem cancels_on_steps_combined_of_block {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IsAdmissibleExtension N) (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (hL : Uniform2 (fun o α => coordFamily2 α o)) (α : κ) (B : SignedDigitExpansion)
    (hB : B.Is (coordFamily2 α)) (hoff : B.isLocalOffBlock (fun o (β : {β // β ≠ α}) => coordFamily2 β o)) :
    Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (K.U.sumAdmissibleExtensions N hN coordFamily2) := by
  haveI := w.toLocalExpansionData.toExt.isDense
  obtain ⟨hu, -⟩ := nondegenerate_family_iff.1 hL
  obtain ⟨Λ, hCoeffBound15, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.sumAdmissibleExtensions N hN coordFamily2 = coneSum Finset.univ fun γ => Λ.part γ (coordFamily2 γ) := (hCoeffBound15 coordFamily2 hL).symm
  rw [e]
  refine cancels_on_steps_box_sum w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact cancelsOnSteps_of_on2 w.toLocalExpansionData B (DigitPartitions.on_of_fixed hB (Λ.fix γ _ (hu γ)))
  · have hWitness : B.isLocalOffBlock (coordFamily2 γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (orthogonality_of_coordinate_separation2 w.toLocalExpansionData B (Λ.outputNode γ _ (hu γ)) (Invariant2.agreeOff (Λ.fix γ _ (hu γ)) hWitness)).1

theorem combined_cancels_and_gram_zero {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IsAdmissibleExtension N) (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (hL : Uniform2 (fun o α => coordFamily2 α o)) (B : SignedDigitExpansion)
    (hoff : B.isLocalOffBlock (fun o α => coordFamily2 α o)) :
    Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (K.U.sumAdmissibleExtensions N hN coordFamily2) ∧ pairing2 (B.neg2 w.W) (K.U.sumAdmissibleExtensions N hN coordFamily2) = 0 := by
  haveI := w.toLocalExpansionData.toExt.isDense
  obtain ⟨hu, -⟩ := nondegenerate_family_iff.1 hL
  obtain ⟨Λ, hCoeffBound15, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.sumAdmissibleExtensions N hN coordFamily2 = coneSum Finset.univ fun γ => Λ.part γ (coordFamily2 γ) := (hCoeffBound15 coordFamily2 hL).symm
  have hk : ∀ γ, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.part γ (coordFamily2 γ)) ∧ pairing2 (B.neg2 w.W) (Λ.part γ (coordFamily2 γ)) = 0 := by
    intro γ
    have hWitness : B.isLocalOffBlock (coordFamily2 γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := orthogonality_of_coordinate_separation2 w.toLocalExpansionData B (Λ.outputNode γ _ (hu γ)) (Invariant2.agreeOff (Λ.fix γ _ (hu γ)) hWitness)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨cancels_on_steps_box_sum w B _ _ fun γ => (hk γ).1,
    gram_box_sum_eq_zero w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
