/- Reading edition
Extends a uniform family of weight profiles indexed by κ to injectively chosen slots
paired with a Galois automorphism, and combines the resulting vanishing weight data into a
graded family agreeing on chosen slots.
-/

module
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.S.SelectorSlotSumPolarity
public import P.AuxiliaryBounds.S.SlotSumGramEstimates
public import P.AuxiliaryBounds.S.SelectorSlotEnergyBounds
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace SlotExtension
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem combinedPart_eq_zero_of_absent {sc' : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : stepSet2, w.VanishingWeights sc' i.1.2 (AlgNumbers i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ stepSet2) :
    w.selectorSlotSum stepSet2 J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold Setup2.selectorSlotSum
  simp only [hγ, dif_neg, not_false_eq_true]
  exact ZeroEstimates.finset_box_sum_zero3 _

def castWeights {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.VanishingWeights sc β q b) : w.VanishingWeights sc β q b' :=
  h ▸ J

theorem castWeights_Y {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.VanishingWeights sc β q b) : (castWeights w h J).Y = J.Y := by
  subst h
  rfl

end SlotExtension

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem StructuralData.exists_of_selected_slots {sc sc' : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc' i.1.2 (AlgNumbers i.1.1) (a i.1)) (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ sc'.T)
    (hOmegaEq6 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, IsDecreasingProfile sc.n (a i)) (hε : stepSet2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * stepSet2.card * sc'.e ≤ sc.e) (hLogRatioLeT3 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (stepSet2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.supportedSet * (stepSet2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (hoLeOne : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.StructuralData sc ν AlgNumbers a o, (∀ γ X, Λ.part γ X = w.selectorSlotSum stepSet2 J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ stepSet2) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, galoisMomentSum sc a γ = galoisMomentSum sc' a γ := fun γ => by simp only [galoisMomentSum, hn]
  have hfg : ∀ γ, galoisPairingSum sc a γ = galoisPairingSum sc' a γ := fun γ => by simp only [galoisPairingSum, hn]
  have hTNonneg : 0 ≤ sc.T := by have := sc.hundred_le_T; linarith
  refine ⟨{ part := fun γ => w.selectorSlotSum stepSet2 J γ
            eqv := fun γ => ?_
            outputNode := fun γ X hX => SlotExtension.selectorSlotSum_inFixedPolar w stepSet2 ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            mem_all := fun X hX => w.isGoodCombinedPoint_selectorSlotSum hω stepSet2 ha0 hs J hOmegaEq6 hn hτ hY hε he hLogRatioLeT3 hN hG X hX
            gram_error_le := fun γ X hX => by rw [hfm]; exact SlotExtension.gram_slotSum_partition_close w stepSet2 ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact SlotExtension.gram_slotSum_lower_bound w stepSet2 ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ hTNonneg hT 2))
            gram := fun γ X hX => by rw [hfg]; exact SlotExtension.abs_normSq_selectorSlotSum_sub_le w stepSet2 ha0 J hc ho γ hX
            norm_sq_eq_weighted_step_sum := fun γ X hX => by
              rw [← hn, ← hY]
              exact SlotExtension.normSq_selectorSlotSum_le w stepSet2 ha0 J hc ho γ hX hoLeOne }, fun γ X => rfl,
    fun γ hγ => SlotExtension.combinedPart_eq_zero_of_absent w stepSet2 J hγ⟩
  · intro g E hE
    unfold Setup2.selectorSlotSum
    rw [smul_finset_box_sum]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact action_zero g
  · intro g hg
    unfold Setup2.selectorSlotSum
    rw [smul_finset_box_sum]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact action_zero g

open Classical in
def extendProfile {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos weights7 0 i.1 else 0

end Setup2

namespace SlotExtension
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
def slotSet {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem mem_slotSet {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ slotSet pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold slotSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_slotSet {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (slotSet pos σ).card = Fintype.card κ := by
  classical
  unfold slotSet
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem extendProfile_apply_pos {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (weights7 : κ → ℕ → ℝ → ℝ≥0) (α : κ) : Setup2.extendProfile pos σ weights7 (pos α, σ) = weights7 α := by
  unfold Setup2.extendProfile
  rw [if_pos rfl]
  exact hpos.extend_apply weights7 0 α

theorem extendProfile_eq_zero_of_not_mem {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ slotSet pos σ, Setup2.extendProfile pos σ weights7 i = 0 := by
  intro i hi
  unfold Setup2.extendProfile
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((mem_slotSet pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def slotWeight4 {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UniformScaleFamily scale11 σ κ weights7 β c) {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IsAdmissibleExtension fun α => AlgNumbers (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.VanishingWeights scale11 p.2 (AlgNumbers p.1) (Setup2.extendProfile pos σ weights7 p) := by
  subst hp
  exact castWeights w (extendProfile_apply_pos hpos σ weights7 α).symm (U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2)

def slotWeights {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UniformScaleFamily scale11 σ κ weights7 β c) {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IsAdmissibleExtension fun α => AlgNumbers (pos α)) :
    ∀ i : slotSet pos σ, w.VanishingWeights scale11 i.1.2 (AlgNumbers i.1.1) (Setup2.extendProfile pos σ weights7 i.1) := fun i =>
  slotWeight4 w U hpos hN ((mem_slotSet pos σ i.1).1 i.2).choose i.1 ((mem_slotSet pos σ i.1).1 i.2).choose_spec

theorem slotWeights_Y {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UniformScaleFamily scale11 σ κ weights7 β c) {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IsAdmissibleExtension fun α => AlgNumbers (pos α)) (α : κ) (h : (pos α, σ) ∈ slotSet pos σ) :
    (slotWeights w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (slotWeight4 w U hpos hN α' (pos α, σ) hp).Y = (U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact castWeights_Y w _ _
  exact key _ _

end SlotExtension

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem UniformScaleFamily.weightedColumnBlocks {sc scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UniformScaleFamily scale11 σ κ weights7 β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.IsAdmissibleExtension fun α => AlgNumbers (pos α)) (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ scale11.T)
    (hOmegaEq6 : scale11.ω = sc.ω) (hn : scale11.n = sc.n) (hτ : scale11.τ = sc.τ) (hY : scale11.Y = sc.Y) (hT : sc.T ≤ scale11.T)
    (hs : ∀ α, IsDecreasingProfile sc.n (weights7 α)) (hε : Fintype.card κ * scale11.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * scale11.e ≤ sc.e) (hLogRatioLeT3 : Real.log (scale11.G / scale11.e) ≤ sc.T)
    (hCutCondition : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supportedSet * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * scale11.G ≤ sc.G) {o : ℝ} (hoLeOne : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * scale11.e * scale11.T ^ 2 ≤ o) :
    ∃ Λ : w.StructuralData sc ν AlgNumbers (extendProfile pos σ weights7) o,
      (∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun t α => X (pos α) t) →
        Λ.point2 X = U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := SlotExtension.card_slotSet (L := L) hpos σ
  have hs' : ∀ i, IsDecreasingProfile sc.n (extendProfile pos σ weights7 i) := by
    intro i
    by_cases hi : i ∈ SlotExtension.slotSet pos σ
    · obtain ⟨α, rfl⟩ := (SlotExtension.mem_slotSet pos σ i).1 hi
      rw [SlotExtension.extendProfile_apply_pos hpos σ weights7 α]
      exact hs α
    · rw [SlotExtension.extendProfile_eq_zero_of_not_mem pos σ weights7 i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hNotMemOfNotInRange : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ SlotExtension.slotSet pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (SlotExtension.mem_slotSet pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, hLambdaSpec, hLambdaAux⟩ := StructuralData.exists_of_selected_slots w (SlotExtension.slotSet pos σ) (SlotExtension.extendProfile_eq_zero_of_not_mem pos σ weights7)
    (SlotExtension.slotWeights w U hpos hN) hω hc hOmegaEq6 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) hLogRatioLeT3 (by rw [hcard]; exact hCutCondition) (by rw [hcard]; exact hG) hoLeOne ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => hLambdaAux γ (hNotMemOfNotInRange γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.isDense w.toLocalExpansionData.toExt
  have hRestrictedX := (nondegenerate_family_iff (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hRestrictedX.2 (x := y) fun α =>
    ⟨(U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2).outputNode _ (hRestrictedX.1 α),
      (U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2).fix _ (hRestrictedX.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.selectorSlotSum (SlotExtension.slotSet pos σ) (SlotExtension.slotWeights w U hpos hN) γ (X γ)
    with hf
  have hFPosEqY : ∀ α, f (pos α) = y α := by
    intro α
    have hPosMemIff : ∀ τ', ((pos α, τ') ∈ SlotExtension.slotSet pos σ ↔ τ' = σ) := by
      intro τ'
      rw [SlotExtension.mem_slotSet]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show coneSum Finset.univ _ = y α
    refine (congrArg (coneSum Finset.univ) (funext fun τ' => ?_)).trans (?_ : coneSum Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((hPosMemIff _).2 rfl), if_pos rfl, SlotExtension.slotWeights_Y]
      · rw [dif_neg (fun h' => h ((hPosMemIff _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact hFamilySpec.zero
    rw [ZeroEstimates.boxSum_eq_of_extra_zero hFamilySpec _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [coneSum]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [hFPosEqY]
      exact hmem α
    · rw [hf]
      simp only
      rw [SlotExtension.combinedPart_eq_zero_of_absent w _ _ (hNotMemOfNotInRange γ hγ)]
      exact hFamilySpec.zero
  have hLambdaEqBoxSum : Λ.point2 X = coneSum Finset.univ f := by
    unfold StructuralData.point2
    simp only [hLambdaSpec, hf]
  rw [hLambdaEqBoxSum, ZeroEstimates.boxSum_eq_of_extra_zero hFamilySpec f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← ZeroEstimates.boxSum_comp_injective hFamilySpec f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold UniformScaleFamily.sumAdmissibleExtensions
    exact congrArg _ (funext hFPosEqY)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [SlotExtension.combinedPart_eq_zero_of_absent w _ _ (hNotMemOfNotInRange γ hr)]
    rfl

variable {w} in
def UniformScaleFamily.Good {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UniformScaleFamily scale11 σ κ weights7 β c) (sc : InfiniteDepthScaling) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.IsAdmissibleExtension fun α => AlgNumbers (pos α),
    ∃ Λ : w.StructuralData sc ν AlgNumbers (extendProfile pos σ weights7) o,
      (∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun t α => X (pos α) t) →
        Λ.point2 X = U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem UniformScaleFamily.is_growth_function {sc scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UniformScaleFamily scale11 σ κ weights7 β c) (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ scale11.T)
    (hOmegaEq6 : scale11.ω = sc.ω) (hn : scale11.n = sc.n) (hτ : scale11.τ = sc.τ) (hY : scale11.Y = sc.Y) (hT : sc.T ≤ scale11.T)
    (hs : ∀ α, IsDecreasingProfile sc.n (weights7 α)) (hε : Fintype.card κ * scale11.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * scale11.e ≤ sc.e) (hLogRatioLeT3 : Real.log (scale11.G / scale11.e) ≤ sc.T)
    (hCutCondition : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supportedSet * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * scale11.G ≤ sc.G) {o : ℝ} (hoLeOne : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * scale11.e * scale11.T ^ 2 ≤ o) :
    U.Good sc o := by
  intro ν _ _ AlgNumbers _ pos hpos hN
  exact UniformScaleFamily.weightedColumnBlocks w U pos hpos hN hω hc hOmegaEq6 hn hτ hY hT hs hε he hLogRatioLeT3 hCutCondition hG hoLeOne ho

end Setup2

end ZeroEstimates.Field.Quantitative2
