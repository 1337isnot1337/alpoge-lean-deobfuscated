/- Reading edition
Defines which copy indices are shiftable, meaning every original index and every non-final
copy under a nontrivial automorphism. Then it builds vanishing-weight families with path
approximations for ordered rectangle levels once constants are large.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.S.SlotExtensionOfUniformFamilies
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.O.OrderedCopyProfileProperties
public import P.AuxiliaryBounds.S.SphereCapModulusParameterBounds
public import P.AuxiliaryBounds.O.OrderedLevelParameterBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def isShiftableCopy {κ : Type} {Ps : Finset (Place2 L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : CopyIndex2 κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem exists_ordered_levels_vanishing_weights (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : InfiniteDepthScaling, IsCompatibleRescaling w sc sc₂ g c₂ cF → ∀ sc₁ : InfiniteDepthScaling,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (component2 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], IsDecreasingProfile sc.n a →
        (extendedGrid g sc.T).IsBandConstant a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.VanishingWeights sc₁ component2 N a, ∀ X', Uniform2 X' → w.PathApproximation (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : CopyIndex2 κ Ps sc.n, NeZero (copyModulus (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.StructuralData sc₂ (CopyIndex2 κ Ps sc.n) (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : SampleDomain → ResidueVector w.D (q α)), Λ.part (Sum.inl α) X' = w.sumVanishingWeights (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x))), Uniform2 X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = coneSum Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (InFixedPolar (y τ') ∧ w.PathApproximation (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := ModulusBounds.exists_rescaled_modulus_bounds (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee hScaleCompare hG₂
    hLogBound28 hInitial hNonzero => ?_⟩
  haveI := hNonzero
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).q_le
  obtain ⟨indexFamily, hIndexFamily, hcard, hFamilyProperty⟩ := hc₀ c hc w sc g σ κ iA tA S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, hScaleTwoAux, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, hScaleTwoBounds⟩ := hI
  obtain ⟨hω₁, hn₁, hScaleOneAux, hScaleOneBound⟩ := h₁
  have hW₂ : w.HasWitnessAtScale c₂ sc₂ (extendedGrid g sc.T) sc₂.T := hScaleTwoBounds.2
  have hω : w.Support2 sc₂.ω := hW₂.2.1.supported4
  have hW : w.HasWitnessAtScale c sc g sc.T := h.hGood14.2
  have hWeightPowTenLeT : w.supportedSet ^ 10 ≤ sc.T := hW.2.2
  let selectorSlots : Finset (CopyIndex2 κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => isShiftableCopy σ sc.n i.1
  have ha0 : ∀ i ∉ selectorSlots, copyProfile g σ sc.n iA tA S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ isShiftableCopy σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [copyProfile, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact CopyProfileBounds.copy_profile_inr_of_depth_bound σ iA tA S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.hundred_le_T]) (by norm_num)
  have hExistsVanishingWeights : ∀ α τ', ∃ J' : w.VanishingWeights sc₁ τ' (q α) ((twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep),
      J'.Y = (J α τ').Y := fun α τ' =>
    Setup2.VanishingWeights.of_le_params w (J α τ') hω₁ hn₁ hScaleOneAux hScaleOneBound hT hee hScaleCompare (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, hScaleOneBound, hn₁]; exact indexFamily α)
  have hSlotWeightsExist : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.VanishingWeights sc₁ τ' (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (copyProfile g σ sc.n iA tA S (Sum.inr x, τ')),
        ∀ X', Uniform2 X' → w.PathApproximation (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    hInitial τ' _ _ (CopyProfileBounds.copy_profile_inr_decreasing σ iA tA S h.depth sc.one_le_n x τ')
      (CopyProfileBounds.copy_profile_inr_band_constant σ iA tA S sc.T x τ') (CopyProfileBounds.copy_profile_inr_apply σ iA tA S x τ')
      (hIndexFamily x).1 (hIndexFamily x).2
  let slotWeights : ∀ (γ : CopyIndex2 κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.VanishingWeights sc₁ τ' (copyModulus (Ps := Ps) g sc.T sc.n q γ) (copyProfile g σ sc.n iA tA S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.VanishingWeights sc₁ τ' (copyModulus (Ps := Ps) g sc.T sc.n q γ) (copyProfile g σ sc.n iA tA S (γ, τ')))
      (fun α => (hExistsVanishingWeights α τ').choose) (fun x => (hSlotWeightsExist x τ').choose) γ
  let selectorWeights : ∀ i : selectorSlots, w.VanishingWeights sc₁ i.1.2 (copyModulus (Ps := Ps) g sc.T sc.n q i.1.1) (copyProfile g σ sc.n iA tA S i.1) :=
    fun i => slotWeights i.1.1 i.1.2
  have hSelectorCardLeTPowFive : (selectorSlots.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : selectorSlots.card ≤ Fintype.card (CopyIndex2 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (selectorSlots.card : ℝ) ≤ (Fintype.card (CopyIndex2 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, hScaleAux, ho, hc⟩ := LevelParameters.ordered_level_parameter_bounds sc.hundred_le_T hT₂ he₁ he₂ sc₂.power_bound hSelectorCardLeTPowFive
    hFamilyProperty hWeightPowTenLeT (by linarith [sc₁.threshold_le_half, sc₁.hundred_le_T]) hG₂
  have hst : ∀ i : CopyIndex2 κ Ps sc.n × (L ≃ₐ[ℚ] L), IsDecreasingProfile sc₂.n (copyProfile g σ sc.n iA tA S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').toBoundedStep
    · rw [hn₂]; exact CopyProfileBounds.copy_profile_inr_decreasing σ iA tA S h.depth sc.one_le_n x τ'
  obtain ⟨Λ, hLambdaAux, hLambdaProperty⟩ := Setup2.StructuralData.exists_of_selected_slots w (sc := sc₂) (sc' := sc₁) selectorSlots ha0 selectorWeights hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (hScaleOneBound.trans hScaleTwoAux.symm) hT₁.ge hst hε he hLogBound28 hN hG hScaleAux
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => hLambdaProperty _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (hLambdaAux (Sum.inl α) X').trans ?_
    unfold Setup2.selectorSlotSum Setup2.sumVanishingWeights
    refine congrArg (coneSum Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ selectorSlots from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (hExistsVanishingWeights α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.selectorSlotSum selectorSlots selectorWeights (Sum.inr x) X' from hLambdaAux _ X']
    unfold Setup2.selectorSlotSum
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ selectorSlots
    · right
      simp only [dif_pos hm]
      exact ⟨(selectorWeights ⟨_, hm⟩).outputNode X' hX', (hSlotWeightsExist x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
