/- Reading edition
Shows that matching reindexed families yield good combined points after replacing one
nondegenerate coordinate or swapping two profiles at a fixed automorphism.
-/

module
public import P.AuxiliaryBounds.T.TwoCoordinateFamilyReindexing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.HasRationalApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

variable {c₂ cF : ℕ} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {betaScale2 : ℝ}
  {frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem good_combined_point_update (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hX : Uniform2 fun o γ => X γ o)
    (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) {o : ℝ} (Λ : w.StructuralData sc ν AlgNumbers a o) (X' : SampleDomain → ResidueVector w.D (AlgNumbers x)) (hX' : Uniform2 X') :
    w.IsGoodCombinedPoint sc frame4.a (fun α => α.elim (w.galoisIntegerLift 1 X') fun γ => w.galoisIntegerLift 1 (frame4.U γ))
      (Λ.point2 (Function.update X x X')) := by
  have hω : w.Support2 sc.ω := K.hGood14.2.2.1.supported4
  obtain ⟨-, -, -, -, -, hHeightAux15, hHeightBound29, hRatApprox2⟩ := hSumHeightLe
  have hXm : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.mp hX).1
  have hU : ∀ γ, Uniform2 (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.reindex3 w hω (optionOtherIndicesEquiv x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.isGoodCombinedPoint_sum hU)
  simp only [Equiv.symm_symm] at h2
  have ha : frame4.a = fun i => a (optionOtherIndicesEquiv x y hxy i.1, i.2) := funext hRatApprox2
  have hV : (fun α : Option (OtherIndices2 x y ⊕ Unit) => α.elim (w.galoisIntegerLift 1 X') fun γ => w.galoisIntegerLift 1 (frame4.U γ)) =
      fun β => w.galoisIntegerLift 1 (Function.update X x X' (optionOtherIndicesEquiv x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [optionOtherIndicesEquiv]
    · simp [optionOtherIndicesEquiv, hHeightBound29, Function.update_of_ne γ.2.1]
    · cases u; simp [optionOtherIndicesEquiv, hHeightAux15, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem good_combined_point_swap (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hX : Uniform2 fun o γ => X γ o)
    (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.StructuralData sc ν AlgNumbers a' o') :
    w.IsGoodCombinedPoint sc (frame4.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) frame4.V (Λ'.point2 X) := by
  have hω : w.Support2 sc.ω := K.hGood14.2.2.1.supported4
  obtain ⟨-, -, hThirdCondition, -, -, hHeightAux15, hHeightBound29, hRatApprox2⟩ := hSumHeightLe
  have hXm : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.mp hX).1
  have hs : ∀ i, IsDecreasingProfile sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.reindex3 w hω (optionOtherIndicesEquiv x y hxy).symm hs (Λ'.isGoodCombinedPoint_sum hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : frame4.V = fun β => w.galoisIntegerLift 1 (X (optionOtherIndicesEquiv x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [ProfilePerturbationData.V, optionOtherIndicesEquiv, hThirdCondition]
    · simp [ProfilePerturbationData.V, optionOtherIndicesEquiv, hHeightBound29]
    · cases u; simp [ProfilePerturbationData.V, optionOtherIndicesEquiv, hHeightAux15]
  have hinj : Function.Injective
      (fun j : Option (OtherIndices2 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (optionOtherIndicesEquiv x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((optionOtherIndicesEquiv x y hxy).injective h.1) h.2
  have ha : frame4.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (optionOtherIndicesEquiv x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have hMapSwap := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at hMapSwap
    simp only [Function.comp_apply, hRatApprox2]
    rw [hMapSwap]
    rfl
  rw [ha, hV]
  exact h2

end ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.HasRationalApprox
