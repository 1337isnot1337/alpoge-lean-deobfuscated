/- Reading edition
Constructs two involutions composing to a permutation and shows that consistency of the
encoded boxes reduces to invariance of auxiliary data under those involutions.
-/

module

public import P.Auxiliary.L.LocalPermutationBoxTensor

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure CycleLabelDecomposition (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  links_iff_eq : ∀ b : J → Fin 3 → ℕ, (∀ y, CycleLabelStep (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma exists_permutation_certificate (π : Equiv.Perm J) : Nonempty (CycleLabelDecomposition π) := by
  obtain ⟨a, σ, a1, a2, a3, hCycleProperty, hInvolutionProperty⟩ := exists_cycle_labels_and_involutions π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (hCycleProperty s y).1, fun s y => (hCycleProperty s y).2.1, fun s y => (hCycleProperty s y).2.2.1,
    fun s y => (hCycleProperty s y).2.2.2, hInvolutionProperty⟩

namespace CycleLabelDecomposition
variable {π : Equiv.Perm J} (C : CycleLabelDecomposition π) {k : ℕ}

def isAscending (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := binaryDecode k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma fixed_iff_position_eq (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma ne_of_isAscending {s y} (h : C.isAscending s y) : C.σ s y ≠ y := fun e => by simp [isAscending, e] at h
lemma isAscending_partner_iff_not {s y} (h : C.σ s y ≠ y) : C.isAscending s (C.σ s y) ↔ ¬ C.isAscending s y := by
  simp only [isAscending, C.inv, Ne, C.fixed_iff_position_eq] at h ⊢; omega
lemma ascending_sum_eq_moved_indicator (s y) : (indicator2 (C.isAscending s y) + indicator2 (C.isAscending s (C.σ s y)) : F) = indicator2 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.isAscending s y := fun t => C.ne_of_isAscending t h
    simp [h, this]
  · by_cases t : C.isAscending s y <;> simp [C.isAscending_partner_iff_not h, h, t]
lemma decode_certificate_labels (hk : card J ≤ 2 ^ k) (y b i) : cycleLabel (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  binaryEncode_binaryDecode ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma comparison_eq_ascending_indicator (hk : card J ≤ 2 ^ k) (e s y b) :
    finalCost e (C.u k y) (some (s, b)) = indicator2 (C.isAscending s (cond b y (C.σ s y))) := by
  cases b <;> simp [finalCost, C.decode_certificate_labels hk, isAscending, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma pathIndex_eq_iff_same_pair (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s y)) = selectedLabelBits e₁ (C.u k z) s (indicator2 (C.isAscending s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, binaryDecode k (C.a i j) t = binaryDecode k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← binaryEncode_injective.eq_iff, binaryEncode_binaryDecode ((C.lt ..).trans_le hk), binaryEncode_binaryDecode ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.fixed_iff_position_eq s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.isAscending s y <;> by_cases b : C.isAscending s z <;>
    simp only [funext_iff, selectedLabelBits, indicator_eq_one_iff, a, b, ite_true, ite_false, extend_zero_eq_iff, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold isAscending at a b <;> grind

end CycleLabelDecomposition

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure EncodesPermutation (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma EncodesPermutation.act2 {c : J → Option (Bool × Fin τ) → F} (h : EncodesPermutation c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def batchedBoxCoord (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × MaskPayloadIndex R w → F) (p : (J × BoxRow R) × BoxColumn R τ w) : F :=
  boxCoord e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (finalCost (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma labels_eq_certificate_of_consistent (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × MaskPayloadIndex R w → F}
    (h1 : ∀ j, CycleLabelStep (Fintype.equivFin J j) (cycleLabel (u j) true) (cycleLabel (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : pairConsistencyIndicator (batchedBoxCoord e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [pairing_indicator_eq] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, hScaledNOneLe, hANOneLeTagCapacity, hFirstIndexCardLe, hFirstCostLeSize, -⟩ := of_indicator_ne_zero h3 (z, .inl false) t
      rw [funext_iff] at hANOneLeTagCapacity hFirstCostLeSize
      rcases s with (_ | _) | s
      · exact absurd rfl hFirstIndexCardLe
      · rw [← (h.tag z j t hScaledNOneLe).1 fun i => hANOneLeTagCapacity (.inr i)]
        exact ((extend_zero_eq_iff e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 hFirstCostLeSize p).symm
      · simpa [batchedBoxCoord, boxCoord] using hANOneLeTagCapacity (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.links_iff_eq fun z => cycleLabel (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [cycleLabel, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (eq_binaryDecode_of_encode_eq (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (eq_binaryDecode_of_encode_eq (this _ i)) j)

lemma certificate_tag_pairs_consistent (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) :
    TaggedPairing (fun p : J × Bool => c p.1 none = 1) (fun p => indicator2 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (indicator2 (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (taggedPairing_iff_partner_values (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [CycleLabelDecomposition.u])
  rintro ⟨y, b⟩ t
  have t' := (h.act2 (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.act2 y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.act2 y).2 t)
  have := h.tag z _ t₁ ((h.act2 y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma path_pairs_iff_values_agree (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (evalCoeffs : J → V) :
    TaggedPairing (fun y => indicator2 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => indicator2 (C.isAscending s y))
      (fun y => Sum.elim (fun i => (indicator2 (some (s, o) = i) : F)) (selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s y)))) evalCoeffs ↔
    ∀ y, indicator2 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → evalCoeffs y = evalCoeffs (C.σ s y) := by
  refine taggedPairing_iff_partner_values (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := of_indicator_ne_zero (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.pathIndex_eq_iff_same_pair e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.isAscending s y <;> simp [C.isAscending_partner_iff_not n', a]

lemma consistency_eq_invariance_indicator (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    pairConsistencyIndicator (batchedBoxCoord e₁ e₂ e₃ c (C.u k) m) = indicator2 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [pairing_indicator_eq]
  refine bool_indicator_congr ?_
  rw [taggedPairing_iff_on_components (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (indicator_eq_one_iff.1 (this.symm.trans (indicator_eq_one_iff.2 rfl))).symm), Option.forall]
  refine (and_iff_right (certificate_tag_pairs_consistent e₂ h C)).trans ?_
  simp only [Function.comp_def, batchedBoxCoord, boxCoord, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.comparison_eq_ascending_indicator hk, C.ascending_sum_eq_moved_indicator, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (path_pairs_iff_values_agree e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (extend_zero_eq_iff e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((path_pairs_iff_values_agree e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((path_pairs_iff_values_agree e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma box_path_activity (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (y s o) :
    batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      indicator2 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [batchedBoxCoord, boxCoord, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.comparison_eq_ascending_indicator hk, C.ascending_sum_eq_moved_indicator]
lemma box_path_orientation (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (y s o) :
    batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = indicator2 (C.isAscending s y) := by
  simp only [batchedBoxCoord, boxCoord, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.comparison_eq_ascending_indicator hk]
lemma box_tag_activity (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × MaskPayloadIndex R w → F) (y b) :
    batchedBoxCoord e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
