/- Reading edition
Develops selection lemmas choosing moduli and families per index, then bounds the distance
between reductions of combined realizations under two admissible modulus choices by
8|κ|T⁻⁹.
-/

module
public import P.AuxiliaryBounds.M.ModulusSwitchingAndTransvection
public import P.AuxiliaryBounds.S.SingleCoordinateReductionStability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinedPoint_congr {w : Setup2 L} {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UniformScaleFamily scale11 σ κ weights7 β c) {N₁ N₂ : κ → ℕ} (h₁ : U.IsAdmissibleExtension N₁)
    (h₂ : U.IsAdmissibleExtension N₂) {X₁ : ∀ α, SampleDomain → ResidueVector w.D (N₁ α)} {X₂ : ∀ α, SampleDomain → ResidueVector w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.sumAdmissibleExtensions N₁ h₁ X₁ = U.sumAdmissibleExtensions N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem galoisIntegerLift_cast (w : Setup2 L) {n n' : ℕ} (e : n = n') (X : SampleDomain → ResidueVector w.D n)
    (h : (SampleDomain → ResidueVector w.D n) = (SampleDomain → ResidueVector w.D n')) : w.galoisIntegerLift 1 (cast h X) = w.galoisIntegerLift 1 X := by
  subst e
  rfl

theorem selectModulus_of_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    selectModulus S N N' α = N' α := by
  simp [selectModulus, h]

theorem selectModulus_of_not_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    selectModulus S N N' α = N α := by
  simp [selectModulus, h]

theorem selectFamily_heq_of_mem (w : Setup2 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (selectFamily w S Y Y' α) (Y' α) := by
  unfold selectFamily
  split
  · exact cast_heq _ _
  · contradiction

theorem selectFamily_heq_of_not_mem (w : Setup2 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (selectFamily w S Y Y' α) (Y α) := by
  unfold selectFamily
  split
  · contradiction
  · exact cast_heq _ _

theorem lift_selectFamily_of_mem (w : Setup2 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.galoisIntegerLift 1 (selectFamily w S Y Y' α) = w.galoisIntegerLift 1 (Y' α) := by
  unfold selectFamily
  split
  · exact galoisIntegerLift_cast w (selectModulus_of_mem h).symm _ _
  · contradiction

theorem lift_selectFamily_of_not_mem (w : Setup2 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.galoisIntegerLift 1 (selectFamily w S Y Y' α) = w.galoisIntegerLift 1 (Y α) := by
  unfold selectFamily
  split
  · contradiction
  · exact galoisIntegerLift_cast w (selectModulus_of_not_mem h).symm _ _

theorem dist_reduced_swap_le (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.IsAdmissibleModulus2 (N α)) (hN' : ∀ α, K.IsAdmissibleModulus2 (N' α))
      (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) (tailSize : κ → ℕ) [∀ α, NeZero (tailSize α)]
      (Z : ∀ α, SampleDomain → ResidueVector w.D (tailSize α)), (∀ α, K.IsAdmissibleModulus2 (tailSize α)) → (∀ α, tailSize α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → Uniform2 (fun o => ((fun α => selectFamily w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, Uniform2 (fun o α => selectFamily w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, prob (fun o => w.galoisIntegerLift 1 (Y' α) o ≠ w.galoisIntegerLift 1 (Y α) o + m * w.galoisIntegerLift 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.restrictValue p (K.U.sumAdmissibleExtensions N' (K.extension_of_admissible_moduli hN') Y')) (w.restrictValue p (K.U.sumAdmissibleExtensions N (K.extension_of_admissible_moduli hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := dist_reduction_single_update_le hH
  refine ⟨c₂, fun c hc cF w sc g cardBound σ p κ _ _ K N N' _ _ hN hN' Y Y' tailSize _ Z hSizeBound hZAux hStepLe hStepAux m hm hDecomp hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.IsAdmissibleModulus2 (selectModulus S N N' α) := fun S α => by
    unfold selectModulus
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.restrictValue p (K.U.sumAdmissibleExtensions (selectModulus S N N') (K.extension_of_admissible_moduli (hS S)) (selectFamily w S Y Y')))
        (w.restrictValue p (K.U.sumAdmissibleExtensions N (K.extension_of_admissible_moduli hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [combinedPoint_congr K.U (K.extension_of_admissible_moduli (hS ∅)) (K.extension_of_admissible_moduli hN)
        (funext fun α => selectModulus_of_not_mem (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact selectFamily_heq_of_not_mem w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have hInsertStep := hc₂ c hc cF w sc g cardBound σ p κ K a (selectModulus S N N') (selectModulus (insert a S) N N')
        (K.extension_of_admissible_moduli (hS S)) (K.extension_of_admissible_moduli (hS _)) (hS S) (hS _)
        (fun α hα => by simp [selectModulus, hα]) (selectFamily w S Y Y') (selectFamily w (insert a S) Y Y')
        (fun α hα => by
          by_cases hAlphaMem10 : α ∈ S
          · exact (selectFamily_heq_of_mem w Y Y' (Finset.mem_insert_of_mem hAlphaMem10)).trans
              (selectFamily_heq_of_mem w Y Y' hAlphaMem10).symm
          · exact (selectFamily_heq_of_not_mem w Y Y' (by simp [hα, hAlphaMem10])).trans
              (selectFamily_heq_of_not_mem w Y Y' hAlphaMem10).symm)
        (tailSize a) (Z a) (hSizeBound a) (by rw [selectModulus_of_not_mem ha]; exact hZAux a) (hStepLe S a ha) (hStepAux _) m hm hDecomp
        (by
          rw [lift_selectFamily_of_mem w Y Y' (Finset.mem_insert_self a S), lift_selectFamily_of_not_mem w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.restrictValue p (K.U.sumAdmissibleExtensions (selectModulus S N N') (K.extension_of_admissible_moduli (hS S))
              (selectFamily w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add hInsertStep ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [combinedPoint_congr K.U (K.extension_of_admissible_moduli (hS _)) (K.extension_of_admissible_moduli hN')
    (funext fun α => selectModulus_of_mem (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact selectFamily_heq_of_mem w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
