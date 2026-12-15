/- Reading edition
Encodes optional source tags as vectors, proves that equality of codes enforces consistent
lattice values, and bounds the cost of checking this condition.
-/

module

public import P.Auxiliary.T.TaggedTensorNetworkConstruction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma boundedProductExpansion.reindex5 {p : ProductExpansionParams} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → LaurentPoly}
    {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly} (H : boundedProductExpansion p k f component2 V) (e : X' ≃ X) :
    boundedProductExpansion p k (fun x => f (e x)) component2 fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => norm2 p.Frame2.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace TagConsistency
variable {BoxInputIndex BoxTagIndex S InputCodeIndex AuxiliaryBounds : Type} {l : ℕ}

abbrev ConsistencyIndex (S BoxInputIndex : Type) (l : ℕ) := Bool × S × BinaryVector l ⊕ BoxInputIndex × BinaryVector l

def name (nm : S → Option (BoxInputIndex ⊕ BoxTagIndex)) : ConsistencyIndex S BoxInputIndex l → Option (BoxInputIndex ⊕ BoxTagIndex) × BinaryVector l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def consistencyValue (v : S → LatticeExpression l) (x : BoxInputIndex → LatticeExpression l) : ConsistencyIndex S BoxInputIndex l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Deduction2 (nm : S → Option (BoxInputIndex ⊕ BoxTagIndex)) (v : S → LatticeExpression l) (x : BoxInputIndex → LatticeExpression l) : Prop :=
  ∀ a b : ConsistencyIndex S BoxInputIndex l, name nm a = name nm b → consistencyValue v x a = consistencyValue v x b

lemma deduction_of_assignment (nm : S → Option (BoxInputIndex ⊕ BoxTagIndex)) (x : BoxInputIndex → LatticeExpression l) (y : BoxTagIndex → LatticeExpression l) :
    Deduction2 nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : ConsistencyIndex S BoxInputIndex l, consistencyValue (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma Deduction2.extendAssignment2 {nm : S → Option (BoxInputIndex ⊕ BoxTagIndex)} {v : S → LatticeExpression l} {x : BoxInputIndex → LatticeExpression l} (h : Deduction2 nm v x) :
    ∃ y : BoxTagIndex → LatticeExpression l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def centeredMatrixOfCode (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F) (n : Option (BoxInputIndex ⊕ BoxTagIndex) × BinaryVector l) :
    (InputCodeIndex ⊕ AuxiliaryBounds) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (c1_2 (n.1.bind Sum.getLeft?)) (card_fin_fun_le_pow_self (n.1.bind Sum.getRight?))) n.2

lemma name_code_injective (c1_2 : Option BoxInputIndex ↪ (InputCodeIndex → F)) (card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (AuxiliaryBounds → F)) :
    (centeredMatrixOfCode (l := l) c1_2 card_fin_fun_le_pow_self).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := c1_2.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := card_fin_fun_le_pow_self.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {GateIndex BoxOutputIndex BoxRow : Type}

def eraseTagBit (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (s : GateIndex × BoxRow) : Option (BoxInputIndex ⊕ BoxTagIndex) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma unused_tag_iff {tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)} {t : BoxTagIndex} :
    (∀ s, eraseTagBit tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [eraseTagBit, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [eraseTagBit, hs] at e
  exact h b j s (e ▸ hs)

lemma erase_tag_bit_elim (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (x : BoxInputIndex → LatticeExpression l) (y : BoxTagIndex → LatticeExpression l) (j : GateIndex) (s : BoxRow) :
    (eraseTagBit tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold eraseTagBit
  rcases tg j s with _ | _ | _ <;> rfl

def gateRow (w : GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → F) (s : GateIndex × BoxRow) : LatticeExpression l := fun p => w (s.1, .inr (s.2, p))

def ValidAssignment (gateValues : GateIndex → BoxOutputIndex → F) (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (x : BoxInputIndex → LatticeExpression l)
    (w : GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → F) : Prop :=
  (∀ k : GateIndex × BoxOutputIndex, w (k.1, .inl k.2) = gateValues k.1 k.2) ∧ Deduction2 (eraseTagBit tg) (gateRow w) x

lemma eq_sum_valid_assignments [Fintype BoxTagIndex] [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] {E : (BoxOutputIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly}
    {gateValues : GateIndex → BoxOutputIndex → F} {tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)} {v : (BoxInputIndex → LatticeExpression l) → LaurentPoly} (h : IsTaggedContraction E gateValues tg v)
    (x : BoxInputIndex → LatticeExpression l) : v x = ∑ w, indicator2 (ValidAssignment gateValues tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← unused_tag_iff, ← erase_tag_bit_elim]
  refine sum_indicator_eq_of_bij_on (fun y k => Sum.elim (gateValues k.1) (fun p => (eraseTagBit tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deduction_of_assignment _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, eraseTagBit tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, hYSpec⟩ := hw.2.extendAssignment2
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (hYSpec (j, s)) p).symm]

abbrev TagCodeIndex (GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds : Type) := GateIndex × (BoxOutputIndex ⊕ BoxRow × (InputCodeIndex ⊕ AuxiliaryBounds ⊕ Unit))

def consistencyCode (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (c : TagCodeIndex GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds → F) : ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l → (InputCodeIndex ⊕ AuxiliaryBounds) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (c1_2 (some a.1)) 0) a.2

lemma representative_eq_name_code {c1_2 : Option BoxInputIndex → InputCodeIndex → F} {card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F} (h0 : c1_2 none = 0) (hAtZero : card_fin_fun_le_pow_self none = 0)
    (gateValues : GateIndex → BoxOutputIndex → F) (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (a : ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) :
    consistencyCode c1_2 (encodeNetwork c1_2 card_fin_fun_le_pow_self gateValues tg) a = centeredMatrixOfCode c1_2 card_fin_fun_le_pow_self (name (eraseTagBit tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [consistencyCode, centeredMatrixOfCode, name, eraseTagBit, encodeNetwork, h0, hAtZero]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def ValidEncodedAssignment (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (c : TagCodeIndex GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds → F) (x : BoxInputIndex → LatticeExpression l)
    (w : GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → F) : Prop :=
  (∀ k : GateIndex × BoxOutputIndex, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l, consistencyCode c1_2 c a = consistencyCode c1_2 c b → consistencyValue (gateRow w) x a = consistencyValue (gateRow w) x b

lemma valid_encoded_assignment_iff {c1_2 : Option BoxInputIndex ↪ (InputCodeIndex → F)} {card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (AuxiliaryBounds → F)} (h0 : c1_2 none = 0) (hAtZero : card_fin_fun_le_pow_self none = 0)
    (gateValues : GateIndex → BoxOutputIndex → F) (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (x : BoxInputIndex → LatticeExpression l)
    (w : GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → F) : ValidEncodedAssignment c1_2 (encodeNetwork c1_2 card_fin_fun_le_pow_self gateValues tg) x w ↔ ValidAssignment gateValues tg x w := by
  simp only [ValidEncodedAssignment, representative_eq_name_code h0 hAtZero, (name_code_injective c1_2 card_fin_fun_le_pow_self).eq_iff]
  rfl

lemma encoded_assignment_cost_bound [Fintype BoxInputIndex] [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] [Fintype InputCodeIndex] [Fintype AuxiliaryBounds] {ι : Type} {σ : ℕ}
    (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (rc : TagCodeIndex GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds → ι) (hRep4 : BoxInputIndex × BinaryVector l → ι)
    (rw : GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → ι) (hσ : card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) ≤ 2 ^ σ) :
    hasPlainSizeBound (card (GateIndex × BoxOutputIndex) + 1000 * card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) * (card InputCodeIndex + card AuxiliaryBounds + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => indicator2 (ValidEncodedAssignment c1_2 (fun k => z (rc k)) (fun o p => z (hRep4 (o, p))) fun k => z (rw k)) := by
  let := Val.empty2
  have cons := consistency_rule ι (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) ((InputCodeIndex ⊕ AuxiliaryBounds) ⊕ Fin l) Unit σ (fun z => consistencyCode c1_2 fun k => z (rc k))
    (fun z a _ => consistencyValue (gateRow fun k => z (rw k)) (fun o p => z (hRep4 (o, p))) a) hσ ?_ ?_
  · refine congr_fun2 (of_size_le (indicator_and (indicator_forall fun k : GateIndex × BoxOutputIndex => atom_relation (DependsOnOneCoord.coord3 (rw (k.1, .inl k.2)))
      (DependsOnOneCoord.coord3 (rc (k.1, .inl k.2))) (DependsOnOneCoord.coord3 (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => bool_indicator_congr ?_
    simp only [ValidEncodedAssignment, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [DependsOnOneCoord.const _, DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _, DependsOnOneCoord.const _]
    · have : Nonempty ι := ⟨hRep4 (o, p)⟩
      exact DependsOnOneCoord.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
    · exact DependsOnOneCoord.coord3 _

lemma consistency_index_card_le [Fintype BoxInputIndex] [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] :
    card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) ≤ 2 * (card GateIndex * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) + card (BoxInputIndex × BinaryVector l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma tag_code_index_card_le [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] (Λ : ℕ) :
    card (TagCodeIndex GateIndex BoxOutputIndex BoxRow (Fin Λ) (Fin Λ)) ≤ card GateIndex * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) * (2 * Λ + 1) := by
  have hS : card BoxRow ≤ card BoxRow * card (BinaryVector l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma quadratic_base_le_power [Fintype BoxInputIndex] [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] (Λ : ℕ) :
    card (TagCodeIndex GateIndex BoxOutputIndex BoxRow (Fin Λ) (Fin Λ)) + (card (GateIndex × BoxOutputIndex) +
      1000 * card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card GateIndex * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) + card (BoxInputIndex × BinaryVector l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card GateIndex * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) + card (BoxInputIndex × BinaryVector l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have hMLeCube : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (TagCodeIndex GateIndex BoxOutputIndex BoxRow (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (tag_code_index_card_le (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (GateIndex × BoxOutputIndex) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := consistency_index_card_le (BoxInputIndex := BoxInputIndex) (GateIndex := GateIndex) (BoxOutputIndex := BoxOutputIndex) (BoxRow := BoxRow) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma combinedTensor [Fintype BoxInputIndex] [Fintype BoxTagIndex] [Fintype GateIndex] [Fintype BoxOutputIndex] [Fintype BoxRow] {R X : Type} {Λ s : ℕ}
    (e : X ≃ BoxInputIndex × BinaryVector l) {c1_2 : Option BoxInputIndex ↪ (Fin Λ → F)} {card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (Fin Λ → F)} (h0 : c1_2 none = 0)
    (hAtZero : card_fin_fun_le_pow_self none = 0) {gateValues : (R → F) → GateIndex → BoxOutputIndex → F} {tg : (R → F) → GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)}
    (hF : hasGraphSizeBound s fun κ => encodeNetwork c1_2 card_fin_fun_le_pow_self (gateValues κ) (tg κ)) (hΛ : card (ConsistencyIndex (GateIndex × BoxRow) BoxInputIndex l) ≤ 2 ^ Λ) :
    hasPlainSizeBound (s + 10 ^ 6 * (card GateIndex * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) + card (BoxInputIndex × BinaryVector l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l) → F => indicator2 (ValidAssignment (gateValues fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.empty2
  have key := hasGraphSizeBound.use (hF.reindex2 (R := (R ⊕ X) ⊕ GateIndex × (BoxOutputIndex ⊕ BoxRow × BinaryVector l)) fun r => .inl (.inl r))
    (encoded_assignment_cost_bound c1_2 .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine congr_fun2 (of_size_le key ?_) fun z => bool_indicator_congr (valid_encoded_assignment_iff h0 hAtZero ..).symm
  have := quadratic_base_le_power (BoxInputIndex := BoxInputIndex) (GateIndex := GateIndex) (BoxOutputIndex := BoxOutputIndex) (BoxRow := BoxRow) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end TagConsistency
end
end AuxiliaryTheory.SignedSumProduct
