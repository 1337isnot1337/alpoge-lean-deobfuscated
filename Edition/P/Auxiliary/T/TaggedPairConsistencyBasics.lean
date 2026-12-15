/- Reading edition
Defines index types, equal-halves indicators, activity-bit replacement, consistency
inputs, admissible masks and pairing involutions, and proves how a pairing involution
controls equalities among activated rows.
-/

module

public import P.Auxiliary.P.PairedFlagTransfer

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev MaskIndex (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev squareCoords (x : ℕ) := Bool × Fin (x + 2)
abbrev CombinedMaskIndex (x : ℕ) := MaskIndex x ⊕ squareCoords x
abbrev periodMatrix3 (x w : ℕ) := CombinedMaskIndex x ⊕ MaskIndex x × Fin w
abbrev FourVertexGadgets (x w : ℕ) := Bool → (periodMatrix3 x w ⊕ (BlockCoordinate x w ⊕ TaggedSlotIndex x w) ⊕ Bool × BlockCoordinate x w → F) → LaurentPoly
abbrev MaskPayloadIndex (J T : Type) (x w : ℕ) := (J × TransferRowIndex (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev SlotFactorFamily (J CodeBit T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ CodeBit) ⊕ J × BlockCoordinate c w) ⊕ MaskPayloadIndex J T x w → F) → LaurentPoly

variable {x w : ℕ} {J CodeBit T L : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype L]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (c : J → Bool ⊕ CodeBit → F)

def equalHalvesIndicator (t : Bool × L → F) : LaurentPoly := indicator2 (∀ k, t (false, k) = t (true, k))
def replaceActivityBit (b : J → F) (p : J × (Bool ⊕ CodeBit)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def pairConsistencyInput (u : J → periodMatrix3 x w → F) (o : Option (MaskIndex x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend intervalProjection2 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def squareInterp (c : Bool ⊕ CodeBit → F) (u : periodMatrix3 x w → F) (σ : TaggedSlotIndex x w → F)
    (y : BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * equalHalvesIndicator t
  else indicator2 (u = 0 ∧ σ = 0) * equalHalvesIndicator t
def translateWitt (m : J → CombinedMaskIndex x → F) (σ : J → TaggedSlotIndex x w → F) (κ : squareCoords x) (y : MaskPayloadIndex J T x w → F) : LaurentPoly :=
  paddedTensor κ.2 (Sum.elim (Sum.elim (replaceActivityBit c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def partner2 : J → J := (inv2 c).choose
def DegreeCompatible (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def HasSparseSupport : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hWitness a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hWitness a
def TrueBranchIndependent : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def AdmissibleMask (act : F) (m : CombinedMaskIndex x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  hWitness (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * hWitness fun r => m (.inl r)

lemma ne_one_iff_eq_zero {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma chosen_pairing_is_involution (h : hasOppositePairs c) : isPairingInvolution c (partner2 c) := by
  exact (inv2 c).choose_spec h

variable {A c} {π : J → J}
lemma pairing_involution_side_properties (h : isPairingInvolution c π) (j) :
    π (π j) = j ∧ (π j = j → DegreeCompatible c j) ∧ (π j ≠ j → (DegreeCompatible c (π j) ↔ ¬ DegreeCompatible c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [DegreeCompatible, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma paired_activity_and_side_bits (h : isPairingInvolution c π) {j} (n : π j ≠ j) (a : DegreeCompatible c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma fixed_point_inactive (h : isPairingInvolution c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma paired_index_active (h : isPairingInvolution c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma pairing_after_activity_replacement (h : isPairingInvolution c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    hasOppositePairs (fun j k => replaceActivityBit c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, sameActiveKey (fun j k => replaceActivityBit c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.sub2 _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma same_key_eq_iff_paired_eq (h : isPairingInvolution c π) (y : J → L → F) :
    (∀ i j, sameActiveKey c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.sub2 c (fun _ e => ⟨e, paired_index_active h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma supportFunction (h1 : HasSparseSupport A) {c : Bool ⊕ CodeBit → F} {u σ y t} (h : squareInterp A c u σ y t ≠ 0) :
    AdmissibleMask (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold squareInterp at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := SignedSumProduct.of_indicator_ne_zero (left_ne_zero_of_mul h)
    simp [AdmissibleMask, hWitness, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma prod_pair_consistency_indicators {u : J → periodMatrix3 x w → F} (z : ∀ j, AdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, pairConsistencyIndicator (pairConsistencyInput intervalProjection2 em c u o) = indicator2 (hasOppositePairs c ∧ ∀ j, u j = u (partner2 c j)) := by
  have S := fun π (hI : isPairingInvolution c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.sub2 (V := Fin w) (fun j k => pairConsistencyInput intervalProjection2 em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, paired_index_active hI a⟩, ⟨by_contra fun n => ne_one_iff_eq_zero.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => extend_zero_eq_iff intervalProjection2 (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [pairConsistencyIndicator, prod_boolIndicator]
  refine bool_indicator_congr ⟨fun H => ?_, fun ⟨hWitness, hu⟩ o => ?_⟩
  · have hWitness : hasOppositePairs c := by simpa [hasOppositePairs, sameActiveKey, pairConsistencyInput, extend_zero_eq_iff] using (H none).1
    have hI := chosen_pairing_is_involution c            hWitness
    have hm : ∀ j k, u j (.inl k) = u (partner2 c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (extend_zero_eq_iff em (u j ∘ Sum.inl) (u (partner2 c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨hWitness, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (ne_one_iff_eq_zero.1 b), (z _).2 r i (ne_one_iff_eq_zero.1 (by rwa [hm] at b))]
  · have T := S _ (chosen_pairing_is_involution c hWitness) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [pairConsistencyInput, hu i]⟩

lemma slot_mask_pairing_consistency (h : isPairingInvolution c π) {m : J → CombinedMaskIndex x → F} (z : ∀ j, AdmissibleMask (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : squareCoords x) : hasOppositePairs (fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, sameActiveKey (fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact pairing_after_activity_replacement h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma paired_slots_eq_iff_same_key_eq (h : isPairingInvolution c π) {m : J → CombinedMaskIndex x → F} {σ : J → TaggedSlotIndex x w → F}
    (z : ∀ j, AdmissibleMask (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : squareCoords x, ∀ i j, sameActiveKey (fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((slot_mask_pairing_consistency h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((slot_mask_pairing_consistency h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (ne_one_iff_eq_zero.1 a), z' _ b c k (ne_one_iff_eq_zero.1 (by rwa [e j] at a))]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
