/- Reading edition
Defines consistency indices, naming and value maps for tagged source slots, shows
consistent values factor through shared variables, and proves encoded validity matches the
direct definition with explicit circuit size bounds.
-/

module

public import P.Auxiliary.D.DyadicBlockTaggedContractions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma boundedProductExpansion.reindex5 {p : ProductExpansionParams} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → LaurentPoly} {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly} (H : boundedProductExpansion p k f component2 V)
    (e : X' ≃ X) :
    boundedProductExpansion p k (fun x => f (e x)) component2 fun κ x => V κ (e x) := by
  unfold boundedProductExpansion at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace BoxCircuit
variable {ExtraInput ExtraIndex S Alpha AuxiliaryBounds : Type} {l : ℕ}

abbrev ConsistencyIndex (S ExtraInput : Type) (l : ℕ) := Bool × S × BinaryVector l ⊕ ExtraInput × BinaryVector l

def name (nm : S → Option (ExtraInput ⊕ ExtraIndex)) : ConsistencyIndex S ExtraInput l → Option (ExtraInput ⊕ ExtraIndex) × BinaryVector l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def consistencyValue (v : S → LatticeExpression l) (x : ExtraInput → LatticeExpression l) : ConsistencyIndex S ExtraInput l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Deduction2 (nm : S → Option (ExtraInput ⊕ ExtraIndex)) (v : S → LatticeExpression l) (x : ExtraInput → LatticeExpression l) : Prop :=
  ∀ a b : ConsistencyIndex S ExtraInput l, name nm a = name nm b → consistencyValue v x a = consistencyValue v x b

lemma deduction_of_assignment (nm : S → Option (ExtraInput ⊕ ExtraIndex)) (x : ExtraInput → LatticeExpression l) (y : ExtraIndex → LatticeExpression l) :
    Deduction2 nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, consistencyValue] <;>
    simp [← h.1]

lemma Deduction2.fillSegmentVertices {nm : S → Option (ExtraInput ⊕ ExtraIndex)} {v : S → LatticeExpression l} {x : ExtraInput → LatticeExpression l} (h : Deduction2 nm v x) :
    ∃ y : ExtraIndex → LatticeExpression l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def centeredMatrixOfCode (encode3 : Option ExtraInput → Alpha → F) (extraEmbed : Option ExtraIndex → AuxiliaryBounds → F) (n : Option (ExtraInput ⊕ ExtraIndex) × BinaryVector l) :
    (Alpha ⊕ AuxiliaryBounds) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (encode3 (n.1.bind Sum.getLeft?)) (extraEmbed (n.1.bind Sum.getRight?))) n.2

lemma centered_matrix_of_code_inj_on (encode3 : Option ExtraInput ↪ (Alpha → F)) (extraEmbed : Option ExtraIndex ↪ (AuxiliaryBounds → F)) :
    (centeredMatrixOfCode (l := l) encode3 extraEmbed).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := encode3.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := extraEmbed.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {GateIndex WireIndex BoxRow : Type}

def eraseTagBit (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (s : GateIndex × BoxRow) : Option (ExtraInput ⊕ ExtraIndex) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma unused_tag_iff {tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)} {t : ExtraIndex} :
    (∀ s, eraseTagBit tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [eraseTagBit, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [eraseTagBit, hj] at e
  exact h b j s (e ▸ hj)

lemma erase_tag_bit_elim (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (x : ExtraInput → LatticeExpression l) (y : ExtraIndex → LatticeExpression l)
    (j : GateIndex) (s : BoxRow) :
    (eraseTagBit tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [eraseTagBit]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def gateRow (w : GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → F) (s : GateIndex × BoxRow) : LatticeExpression l := fun p => w (s.1, .inr (s.2, p))

def ValidAssignment (gateCoeffs : GateIndex → WireIndex → F) (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (x : ExtraInput → LatticeExpression l)
    (w : GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → F) : Prop :=
  (∀ k : GateIndex × WireIndex, w (k.1, .inl k.2) = gateCoeffs k.1 k.2) ∧ Deduction2 (eraseTagBit tg) (gateRow w) x

lemma eq_sum_valid_assignments [Fintype ExtraIndex] [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow]
    {E : (WireIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly} {gateCoeffs : GateIndex → WireIndex → F} {tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)}
    {v : (ExtraInput → LatticeExpression l) → LaurentPoly} (h : IsTaggedContraction E gateCoeffs tg v) (x : ExtraInput → LatticeExpression l) :
    v x = ∑ w, indicator2 (ValidAssignment gateCoeffs tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sum_indicator_eq_of_bij_on (fun y k => Sum.elim (gateCoeffs k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert deduction_of_assignment (eraseTagBit tg) x y using 1
    exact funext fun s => (erase_tag_bit_elim tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.fillSegmentVertices
    refine ⟨y, fun t ht => hy0 t (unused_tag_iff.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [erase_tag_bit_elim] at e
      exact e.symm

abbrev TagCodeIndex (GateIndex WireIndex BoxRow Alpha AuxiliaryBounds : Type) := GateIndex × (WireIndex ⊕ BoxRow × (Alpha ⊕ AuxiliaryBounds ⊕ Unit))

def consistencyCode (encode3 : Option ExtraInput → Alpha → F) (c : TagCodeIndex GateIndex WireIndex BoxRow Alpha AuxiliaryBounds → F) :
    ConsistencyIndex (GateIndex × BoxRow) ExtraInput l → (Alpha ⊕ AuxiliaryBounds) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (encode3 (some a.1)) 0) a.2

lemma representative_eq_name_code {encode3 : Option ExtraInput → Alpha → F} {extraEmbed : Option ExtraIndex → AuxiliaryBounds → F} (h0 : encode3 none = 0)
    (hNoneZero2 : extraEmbed none = 0) (gateCoeffs : GateIndex → WireIndex → F) (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool))
    (a : ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) :
    consistencyCode encode3 (encodeNetwork encode3 extraEmbed gateCoeffs tg) a = centeredMatrixOfCode encode3 extraEmbed (name (eraseTagBit tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [consistencyCode, encodeNetwork, centeredMatrixOfCode, name, eraseTagBit, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def ValidEncodedAssignment (encode3 : Option ExtraInput → Alpha → F) (c : TagCodeIndex GateIndex WireIndex BoxRow Alpha AuxiliaryBounds → F) (x : ExtraInput → LatticeExpression l)
    (w : GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → F) : Prop :=
  (∀ k : GateIndex × WireIndex, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ConsistencyIndex (GateIndex × BoxRow) ExtraInput l, consistencyCode encode3 c a = consistencyCode encode3 c b → consistencyValue (gateRow w) x a = consistencyValue (gateRow w) x b

lemma valid_encoded_assignment_iff {encode3 : Option ExtraInput ↪ (Alpha → F)} {extraEmbed : Option ExtraIndex ↪ (AuxiliaryBounds → F)} (h0 : encode3 none = 0)
    (hNoneZero2 : extraEmbed none = 0) (gateCoeffs : GateIndex → WireIndex → F) (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool))
    (x : ExtraInput → LatticeExpression l) (w : GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → F) :
    ValidEncodedAssignment encode3 (encodeNetwork encode3 extraEmbed gateCoeffs tg) x w ↔ ValidAssignment gateCoeffs tg x w := by
  simp [ValidEncodedAssignment, ValidAssignment, Deduction2, encodeNetwork, representative_eq_name_code h0 hNoneZero2, (centered_matrix_of_code_inj_on encode3 extraEmbed).eq_iff]

lemma encoded_assignment_cost_bound [Fintype ExtraInput] [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow] [Fintype Alpha] [Fintype AuxiliaryBounds]
    {ι : Type} {σ : ℕ} (encode3 : Option ExtraInput → Alpha → F) (rc : TagCodeIndex GateIndex WireIndex BoxRow Alpha AuxiliaryBounds → ι)
    (pairIndex3 : ExtraInput × BinaryVector l → ι) (rw : GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → ι)
    (hσ : card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) ≤ 2 ^ σ) :
    hasPlainSizeBound (card (GateIndex × WireIndex) + 1000 * card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) * (card Alpha + card AuxiliaryBounds + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        indicator2 (ValidEncodedAssignment encode3 (fun k => z (rc k)) (fun o p => z (pairIndex3 (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.empty2
  have hι : ∀ a : ConsistencyIndex (GateIndex × BoxRow) ExtraInput l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨pairIndex3 a⟩]
  have hA := indicator_forall fun k : GateIndex × WireIndex => atom_relation (DependsOnOneCoord.coord3 (rw (k.1, .inl k.2)))
    (DependsOnOneCoord.coord3 (rc (k.1, .inl k.2))) (DependsOnOneCoord.coord3 (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := consistency_rule _ _ _ Unit σ (fun z a => consistencyCode encode3 (fun k => z (rc k)) a)
    (fun z a _ => consistencyValue (gateRow fun k => z (rw k)) (fun o p => z (pairIndex3 (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [consistencyCode] <;>
        first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [consistencyValue, gateRow] <;>
        first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _)
  refine congr_fun2 (of_size_le (indicator_and hA hB) ?_) fun z => bool_indicator_congr ?_
  · simp [add_assoc]
  · simp only [ValidEncodedAssignment, funext_iff, forall_const]

lemma consistency_index_card_le [Fintype ExtraInput] [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow] :
    card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) ≤ 2 * (card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) + card (ExtraInput × BinaryVector l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma tag_code_index_card_le [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow] (Λ : ℕ) :
    card (TagCodeIndex GateIndex WireIndex BoxRow (Fin Λ) (Fin Λ)) ≤ card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (BinaryVector l) := Fintype.card_pos
  simp only [TagCodeIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card GateIndex * card WireIndex * Λ),
    Nat.mul_le_mul_left (card GateIndex * card BoxRow * (2 * Λ + 1)) hB]

lemma quadratic_base_le_power [Fintype ExtraInput] [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow] (Λ : ℕ) :
    card (TagCodeIndex GateIndex WireIndex BoxRow (Fin Λ) (Fin Λ)) + (card (GateIndex × WireIndex) +
      1000 * card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) + card (ExtraInput × BinaryVector l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := tag_code_index_card_le (GateIndex := GateIndex) (WireIndex := WireIndex) (BoxRow := BoxRow) (l := l) Λ
  have h2 := consistency_index_card_le (GateIndex := GateIndex) (WireIndex := WireIndex) (BoxRow := BoxRow) (ExtraInput := ExtraInput) (l := l)
  have h3 : card (GateIndex × WireIndex) ≤ card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) = A at *
  generalize card (ExtraInput × BinaryVector l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma combinedTensor [Fintype ExtraInput] [Fintype ExtraIndex] [Fintype GateIndex] [Fintype WireIndex] [Fintype BoxRow] {R X : Type} {Λ s : ℕ}
    (e : X ≃ ExtraInput × BinaryVector l) {encode3 : Option ExtraInput ↪ (Fin Λ → F)} {extraEmbed : Option ExtraIndex ↪ (Fin Λ → F)}
    (h0 : encode3 none = 0) (hNoneZero2 : extraEmbed none = 0) {gateCoeffs : (R → F) → GateIndex → WireIndex → F}
    {tg : (R → F) → GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)}
    (hF : hasGraphSizeBound s fun κ => encodeNetwork encode3 extraEmbed (gateCoeffs κ) (tg κ)) (hΛ : card (ConsistencyIndex (GateIndex × BoxRow) ExtraInput l) ≤ 2 ^ Λ) :
    hasPlainSizeBound (s + 10 ^ 6 * (card GateIndex * card (WireIndex ⊕ BoxRow × BinaryVector l) + card (ExtraInput × BinaryVector l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ GateIndex × (WireIndex ⊕ BoxRow × BinaryVector l) → F => indicator2 (ValidAssignment (gateCoeffs fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.empty2
  have h := hasGraphSizeBound.use (hF.reindex2 (Sum.inl ∘ Sum.inl)) (encoded_assignment_cost_bound encode3 Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine congr_fun2 (of_size_le h ?_) fun z =>
    bool_indicator_congr (valid_encoded_assignment_iff h0 hNoneZero2 _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [quadratic_base_le_power (GateIndex := GateIndex) (WireIndex := WireIndex) (BoxRow := BoxRow) (ExtraInput := ExtraInput) (l := l) Λ]

end BoxCircuit
end
end AuxiliaryTheory.SignedSumProduct
