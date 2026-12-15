/- Reading edition
Permutes rows to balance selected tag weights, constructs bounded layouts preserving
evaluation, and derives the reindexing and size estimates needed for weighted sums.
-/

module

public import P.Auxiliary.S.SlotEncodingAndControlRecovery
import P.Auxiliary.S.SortingAndWeightBalancing

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

namespace WiringConstruction
variable {𝓛 : LayeredLayout} {BoxInputIndex BoxTagIndex AuxiliaryBounds ι : Type} [Fintype BoxTagIndex] [Fintype AuxiliaryBounds]

lemma evaluation_preserved_by_row_perm {GateIndex BoxOutputIndex BoxRow : Type} [Fintype GateIndex] {l : ℕ} {E : (BoxOutputIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly} {gateValues : GateIndex → BoxOutputIndex → F}
    {tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)} {v : (BoxInputIndex → LatticeExpression l) → LaurentPoly} (h : IsTaggedContraction E gateValues tg v) (τ : Equiv.Perm GateIndex) :
    IsTaggedContraction E (fun j => gateValues (τ j)) (fun j => tg (τ j)) v := by
  have u : ∀ z, (∃! s : GateIndex × BoxRow, tg s.1 s.2 = z) → ∃! s : GateIndex × BoxRow, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl BoxRow)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (gateValues j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma right_tag_count_row_perm {GateIndex BoxRow : Type} [Fintype GateIndex] [Fintype BoxRow] (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool))
    (τ : Equiv.Perm GateIndex) : #{s : GateIndex × BoxRow | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : GateIndex × BoxRow | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl BoxRow)) fun s => by simp

variable {ν : BoxInputIndex ≃ Support2 𝓛} {card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (Option AuxiliaryBounds → F)} {TaggedIndex : (ι → F) → Prop}
  {gateValues : (ι → F) → 𝓛.GateIndex → 𝓛.BoxOutputIndex → F} {tg : (ι → F) → 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)}
  {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ι → F) → (BoxInputIndex → LatticeExpression (𝓛.l + 1)) → LaurentPoly} {s N q σ : ℕ}

lemma exists_balanced_row_permutation (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (gateValues x) (tg x)) (h1 : LayoutSizeBound 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card AuxiliaryBounds + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.GateIndex,
    hasGraphSizeBound (s + N * q ^ 50) (fun x => encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (fun j => gateValues x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => isPrimaryTag ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.BoxRow := by
  have hr := h1.expanded_row_card_le (AuxiliaryBounds := AuxiliaryBounds) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := hasGraphSizeBound.exists_weight_balancing_permutation (q := q ^ 2)
    ((Equiv.prodAssoc (BinaryVector 𝓛.T) 𝓛.BlockIndex (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (OutputIndex := 𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (gateValues x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (gateValues x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => isPrimaryTag ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem exists_bounded_evaluation_layout (c0 : card_fin_fun_le_pow_self none = 0) (c1 : ∀ t, card_fin_fun_le_pow_self (some t) none = 1)
    (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (gateValues x) (tg x)) (hw : ∀ x, TaggedIndex x → IsTaggedContraction E (gateValues x) (tg x) (v x))
    (hc : ∀ x, TaggedIndex x → #{p : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T)
    (h1 : LayoutSizeBound 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) : ∃ exists_routing : (ι → F) → Wiring 𝓛,
    (∀ x, TaggedIndex x → (exists_routing x).withinBounds ∧ ∀ w, (exists_routing x).val E w = v x fun o => w (ν o)) ∧
    HasGraphOn TaggedIndex (s + N * q ^ 50 + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) => y.2.elim 1 ((exists_routing x).wiringCode y.1) := by
  obtain ⟨τ, t1, t2⟩ := exists_balanced_row_permutation hF h1 h2 (by omega)
  have hw' := fun x hx => evaluation_preserved_by_row_perm (hw x hx) (τ x)
  have hc' := fun x hx => (right_tag_count_row_perm (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => valid_internal_slot_enumeration (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨buildWiring_isValid (ho x hx) (hw' x hx) h4 (t2 x), buildWiring_val (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

def layoutOutputEquiv (𝓛 : LayeredLayout) : 𝓛.Place2 × BinaryVector 𝓛.T' ≃ Support2 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def cmFieldPropertiesProof (𝓛 : LayeredLayout) : (BinaryVector 𝓛.T → 𝓛.Place2 → F) ≃ (Unit → 𝓛.Place2 × BinaryVector 𝓛.T' → LatticeExpression (𝓛.l + 1)) where
  toFun y _ o := 𝓛.wireValue y (layoutOutputEquiv 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [LayeredLayout.wireValue, layoutOutputEquiv]
  right_inv w := by funext _ o j; simp [LayeredLayout.wireValue, layoutOutputEquiv]

lemma weighted_sum_reindex_embedding {P : ProductExpansionParams} {k : ℕ} {R : Type} [Fintype R] {component2 : R → Option (ℕ × Bool)}
    {f : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly} {V : (R → F) → (𝓛.Place2 × BinaryVector 𝓛.T' → LatticeExpression (𝓛.l + 1)) → LaurentPoly}
    (h : boundedProductExpansion P k (fun w : 𝓛.Place2 × BinaryVector 𝓛.T' → LatticeExpression (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) component2 V) (hQ : 1 ≤ P.Q) (e : R ↪ BinaryVector 𝓛.T × Fin 𝓛.k₀)
    (L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly) (h1 : ∀ y, VarsInRange 0 P.i₀ (L y)) (h2 : ∑ y, norm2 P.Frame2.D (L y) ≤ 2 ^ P.c) :
    IsNearInteger (2 * k / 2 ^ P.Frame2.s) (frameEval P.Frame2.H P.i₀ (∑ y, L y * f y)) (frameEval P.Frame2.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F, indicator2 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ DecodeBudget.Good P.σ component2 fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.wireValue y (layoutOutputEquiv 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((cmFieldPropertiesProof 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(cmFieldPropertiesProof 𝓛).symm.sum_comp fun y => norm2 P.Frame2.D (L y)])
  rw [← (cmFieldPropertiesProof 𝓛).sum_comp, ← (cmFieldPropertiesProof 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((cmFieldPropertiesProof 𝓛).left_inv y).symm
  simp only [← indicator_mul, mul_assoc]
  rw [sum_indicator_injective_extend 0 e e.injective fun κ => indicator2 (DecodeBudget.Good P.σ component2 κ) * V κ fun o => 𝓛.wireValue y (layoutOutputEquiv 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma volume2 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.auxWidth +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.BoxOutputIndex + card 𝓛.BoxRow) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ LayoutSizeBound 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.GateIndex * u ≤ A * 2 ^ 𝓛.T := by
  have hCardGate : card 𝓛.GateIndex = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.BlockIndex) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.auxWidth + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.BlockIndex * u +
      (𝓛.H + 1) * card 𝓛.BlockIndex * (card 𝓛.BoxOutputIndex + card 𝓛.BoxRow) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [LayoutSizeBound, hCardGate, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [hCardGate, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma power_bounds_of_budget {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hAqLe : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans hAqLe
  have hqLe : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans hAqLe
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, hqLe.trans (two_pow_mono (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma combined_cost_le_pow_1030 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end WiringConstruction
end
end AuxiliaryTheory.SignedSumProduct
