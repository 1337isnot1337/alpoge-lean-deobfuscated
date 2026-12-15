/- Reading edition
Shows that equal moduli and heterogeneously equal variables give identical integer lifts,
then establishes a transfer result for families modified at one coordinate.
-/

module
public import P.AuxiliaryBounds.T.TwoCoordinateProfileReindexing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.CoordinateLiftTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem galois_integer_lift_one_eq_of_heq {q q' : ℕ} (h : q = q') {A : SampleDomain → ResidueVector w.D q} {B : SampleDomain → ResidueVector w.D q'} (hAB : HEq A B) :
    w.galoisIntegerLift 1 A = w.galoisIntegerLift 1 B := by
  subst h
  rw [eq_of_heq hAB]

open ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing in
theorem transfer_to_modified_coordinate_family {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsAdmissibleProfileFamily AlgNumbers a)
    {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {betaScale2 : ℝ} {frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)}
    (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) {moduli3 : ν → ℕ} [∀ γ, NeZero (moduli3 γ)] (hK' : K.IsAdmissibleProfileFamily moduli3 a)
    (hQ : ∀ γ, γ ≠ x → moduli3 γ = AlgNumbers γ) {o : ℝ} (Λ' : w.StructuralData sc ν moduli3 a o) (X' : ∀ γ, SampleDomain → ResidueVector w.D (moduli3 γ))
    (hX' : ∀ γ, Uniform2 (X' γ)) (hXBound9 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.IsGoodCombinedPoint sc frame4.a (fun α => α.elim (w.galoisIntegerLift 1 (X' x)) fun γ => w.galoisIntegerLift 1 (frame4.U γ)) (Λ'.point2 X') := by
  have hω : w.Support2 sc.ω := K.hGood14.2.2.1.2.1
  have h := Setup2.IsGoodCombinedPoint.reindex3 w hω (optionOtherIndicesEquiv x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.isGoodCombinedPoint_sum hX')
  obtain ⟨-, -, -, -, -, hUy, hUCoord, ha⟩ := hSumHeightLe
  have ha' : frame4.a = fun i => a ((optionOtherIndicesEquiv x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (OtherIndices2 x y ⊕ Unit) => α.elim (w.galoisIntegerLift 1 (X' x)) fun γ => w.galoisIntegerLift 1 (frame4.U γ)) =
      fun β => w.galoisIntegerLift 1 (X' ((optionOtherIndicesEquiv x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.galoisIntegerLift 1 (frame4.U (.inl γ)) = w.galoisIntegerLift 1 (X' γ.1)
      rw [hUCoord]
      exact (galois_integer_lift_one_eq_of_heq (hQ γ.1 γ.2.1) (hXBound9 γ.1 γ.2.1)).symm
    · show w.galoisIntegerLift 1 (frame4.U (.inr ())) = w.galoisIntegerLift 1 (X' y)
      rw [hUy]
      exact (galois_integer_lift_one_eq_of_heq (hQ y hxy.symm) (hXBound9 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end ZeroEstimates.Field.Quantitative2.LowerBound.CoordinateLiftTransfer
