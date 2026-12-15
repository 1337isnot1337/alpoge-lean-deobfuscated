/- Reading edition
Packages cycle labels and two involutions composing to a permutation as a certificate,
encodes it into box coordinates, and shows the pair consistency indicator singles out the
certificate and checks invariance.
-/

module

public import P.Auxiliary.B.BoxTensorLayoutAndSizeBounds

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
  component2 : ∀ b : J → Fin 3 → ℕ, (∀ y, CycleLabelStep (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma exists_permutation_certificate (π : Equiv.Perm J) : Nonempty (CycleLabelDecomposition π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := exists_cycle_labels_and_involutions π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace CycleLabelDecomposition
variable {π : Equiv.Perm J} (C : CycleLabelDecomposition π) {k : ℕ}

def isAscending (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := binaryDecode k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma fixed_iff_position_eq (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma ne_of_isAscending {s y} (h : C.isAscending s y) : C.σ s y ≠ y :=
  fun e => by simp [isAscending, e] at h
lemma isAscending_partner_iff_not {s y} (h : C.σ s y ≠ y) : C.isAscending s (C.σ s y) ↔ ¬ C.isAscending s y := by
  have := (C.fixed_iff_position_eq s y).not.1 h
  simp only [isAscending, C.inv]; omega
lemma ascending_sum_eq_moved_indicator (s y) : (indicator2 (C.isAscending s y) + indicator2 (C.isAscending s (C.σ s y)) : F) = indicator2 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, bool_indicator_of_false fun r => C.ne_of_isAscending r h]
  · rw [bool_indicator_of_true (p := C.σ s y ≠ y) h, bool_indicator_congr (C.isAscending_partner_iff_not h)]
    by_cases r : C.isAscending s y <;> simp [r]
lemma decode_certificate_labels (hk : card J ≤ 2 ^ k) (y b i) : cycleLabel (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [cycleLabel, CycleLabelDecomposition.u]; exact binaryEncode_binaryDecode ((C.lt _ _).trans_le hk)
lemma comparison_eq_ascending_indicator (hk : card J ≤ 2 ^ k) (e s y b) :
    finalCost e (C.u k y) (some (s, b)) = indicator2 (C.isAscending s (cond b y (C.σ s y))) := by
  cases b <;> simp [finalCost, C.decode_certificate_labels hk, isAscending, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma binaryDecode_eq_iff_labels_eq (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    binaryDecode k (C.a y i) = binaryDecode k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← binaryEncode_binaryDecode ((C.lt y i).trans_le hk), e, binaryEncode_binaryDecode ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma ascending_indicator_eq_extend (s y) : selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s y)) =
    Function.extend e₁ (fun q => binaryDecode k (C.a (cond q.1 (if C.isAscending s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.isAscending s y <;>
    simp only [selectedLabelBits, r, boolIndicator_true, boolIndicator_false, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [CycleLabelDecomposition.u, C.pos]
lemma pathIndex_eq_iff_same_pair (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s y)) = selectedLabelBits e₁ (C.u k z) s (indicator2 (C.isAscending s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.fixed_iff_position_eq s y).not.1 n
  have := C.isAscending_partner_iff_not n
  rw [C.ascending_indicator_eq_extend e₁, C.ascending_indicator_eq_extend e₁]
  refine (funext_iff.trans (extend_zero_eq_iff e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.binaryDecode_eq_iff_labels_eq hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.isAscending s y <;> by_cases r2 : C.isAscending s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end CycleLabelDecomposition

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure EncodesPermutation (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma EncodesPermutation.act2 {c : J → Option (Bool × Fin τ) → F} (h : EncodesPermutation c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def batchedBoxCoord (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × MaskPayloadIndex R w → F) (p : (J × BoxRow R) × BoxColumn R τ
    w) : F :=
  boxCoord e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (finalCost (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma labels_eq_certificate_of_consistent (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    MaskPayloadIndex R w → F}
    (h1 : ∀ j, CycleLabelStep (Fintype.equivFin J j) (cycleLabel (u j) true) (cycleLabel (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : pairConsistencyIndicator (batchedBoxCoord e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [pairing_indicator_eq] at h3; replace h3 := AuxiliaryTheory.SignedSumProduct.of_indicator_ne_zero h3
  have hPermSwap : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((extend_zero_eq_iff e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [batchedBoxCoord, boxCoord] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.component2 fun z => cycleLabel (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show cycleLabel (u (π y)) true = cycleLabel (u y) false from
      funext fun i => congrArg binaryEncode (funext fun j => hPermSwap y (i, j))] at this
  have hl : ∀ z b i, cycleLabel (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [cycleLabel, hPermSwap, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (eq_binaryDecode_of_encode_eq (hl z b i)) j

lemma certificate_tag_pairs_consistent (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) :
    TaggedPairing (fun p : J × Bool => c p.1 none = 1) (fun p => indicator2 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (indicator2 (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.act2 _).1 (by rwa [hi])
  refine (taggedPairing_iff_partner_values (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [CycleLabelDecomposition.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.act2 y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.act2 y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma path_pairs_iff_values_agree (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (valueMap3 : J → V) :
    TaggedPairing (fun y => indicator2 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => indicator2 (C.isAscending
            s y))
      (fun y => Sum.elim (fun i => (indicator2 (some (s, o) = i) : F)) (selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s
          y)))) valueMap3 ↔
    ∀ y, indicator2 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → valueMap3 y = valueMap3 (C.σ s y) := by
  have n : ∀ y, indicator2 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => AuxiliaryTheory.SignedSumProduct.of_indicator_ne_zero (left_ne_zero_of_mul_eq_one a)
  refine taggedPairing_iff_partner_values (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show indicator2 (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.isAscending s y <;> simp [r, C.isAscending_partner_iff_not (n y a)]
  · rw [← C.pathIndex_eq_iff_same_pair e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma consistency_eq_invariance_indicator (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    pairConsistencyIndicator (batchedBoxCoord e₁ e₂ e₃ c (C.u k) m) = indicator2 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (indicator2 (some (s, o) = i) : F)) (selectedLabelBits e₁ (C.u k y) s (indicator2 (C.isAscending s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [batchedBoxCoord, boxCoord, C.comparison_eq_ascending_indicator hk]
  have hInrTrueEq : ∀ y s o, batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      indicator2 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [batchedBoxCoord, boxCoord, C.comparison_eq_ascending_indicator hk, C.ascending_sum_eq_moved_indicator]
  have sr : ∀ y s o, batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      indicator2 (C.isAscending s y) := by
    intro y s o; simp [batchedBoxCoord, boxCoord, C.comparison_eq_ascending_indicator hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × BoxRow R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [pairing_indicator_eq]; refine bool_indicator_congr ((taggedPairing_iff_on_components E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, batchedBoxCoord, boxCoord] at this ⊢
    first | exact (AuxiliaryTheory.SignedSumProduct.indicator_eq_one_iff.1 this.symm).symm | exact (AuxiliaryTheory.SignedSumProduct.indicator_eq_one_iff.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, hInrTrueEq, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (extend_zero_eq_iff e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((path_pairs_iff_values_agree e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, hInrTrueEq, sr, st] at H1
      exact congrFun ((path_pairs_iff_values_agree e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact certificate_tag_pairs_consistent e₂ h C
    simp only [Function.comp_def, E, hInrTrueEq, sr, st]
    refine (path_pairs_iff_values_agree e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma box_path_activity (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (y s o) :
    batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      indicator2 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [batchedBoxCoord, boxCoord, C.comparison_eq_ascending_indicator hk, C.ascending_sum_eq_moved_indicator]
lemma box_path_orientation (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J → Bool × MaskPayloadIndex R w → F) (y s o) :
    batchedBoxCoord e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = indicator2 (C.isAscending s y) := by
  simp [batchedBoxCoord, boxCoord, C.comparison_eq_ascending_indicator hk]
lemma box_tag_activity (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × MaskPayloadIndex R w → F) (y b) :
    batchedBoxCoord e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
