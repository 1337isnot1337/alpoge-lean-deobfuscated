/- Reading edition
Shows tagged contractions are stable under permutations, constructs balancing permutations
and routing data for encoded networks with size bounds, defines layout coordinate
equivalences, and proves auxiliary arithmetic inequalities on parameters.
-/

module
public import P.Auxiliary.W.WiringControlFromEncodedTags
import P.Auxiliary.W.WeightBalancingSortPermutations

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

namespace LayoutEncoding
variable {𝓛 : LayeredLayout} {ExtraInput ExtraIndex AuxiliaryBounds ι : Type} [Fintype ExtraIndex] [Fintype AuxiliaryBounds]

lemma evaluation_preserved_by_row_perm {GateIndex WireIndex BoxRow : Type} [Fintype GateIndex] {l : ℕ} {E : (WireIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly} {gateCoeffs : GateIndex → WireIndex → F}
    {tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)} {v : (ExtraInput → LatticeExpression l) → LaurentPoly} (h : IsTaggedContraction E gateCoeffs tg v) (τ : Equiv.Perm GateIndex) :
    IsTaggedContraction E (fun j => gateCoeffs (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : GateIndex × BoxRow → Prop, (∃! s : GateIndex × BoxRow, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl BoxRow)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : ExtraInput ≃ Support2 𝓛} {extraEmbed : Option ExtraIndex ↪ (Option AuxiliaryBounds → F)} {TaggedIndex : (ι → F) → Prop}
  {gateCoeffs : (ι → F) → 𝓛.GateIndex → 𝓛.WireIndex → F} {tg : (ι → F) → 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)}
  {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ι → F) → (ExtraInput → LatticeExpression (𝓛.l + 1)) → LaurentPoly} {s N q σ : ℕ}

lemma exists_balanced_row_permutation (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x)) (h1 : LayoutSizeBound 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card AuxiliaryBounds + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.GateIndex,
    hasGraphSizeBound (s + N * q ^ 50) (fun x => encodeNetwork (externalTagEmbedding ν) extraEmbed (fun j => gateCoeffs x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => isPrimaryTag ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.BoxRow := by
  have hTenPowFiveLeQ : 10 ^ 5 ≤ q := by omega
  have hSigmaLeQ : σ ≤ q := by omega
  have hR : card 𝓛.GateIndex * card (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ≤ N * q := h1.expanded_row_card_le (by omega)
  let ac : 𝓛.BoxRow ↪ 𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let gateIndexEquiv : (BinaryVector 𝓛.T × 𝓛.BlockIndex) × Fin (𝓛.H + 1) ≃ 𝓛.GateIndex :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := hasGraphSizeBound.exists_weight_balancing_permutation (q := q ^ 2) gateIndexEquiv ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have hqOneLeFortyOne : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have hQPowOneLePowNine : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at hqOneLeFortyOne hQPowOneLePowNine
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ hqOneLeFortyOne
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x)))
      (fun p => wt fun s => isPrimaryTag ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem exists_bounded_evaluation_layout (c0 : extraEmbed none = 0) (c1 : ∀ t, extraEmbed (some t) none = 1)
    (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x)) (hw : ∀ x, TaggedIndex x → IsTaggedContraction E (gateCoeffs x) (tg x) (v x))
    (hc : ∀ x, TaggedIndex x → #{p : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T)
    (h1 : LayoutSizeBound 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) : ∃ exists_routing : (ι → F) → Wiring 𝓛,
    (∀ x, TaggedIndex x → (exists_routing x).withinBounds ∧ ∀ w, (exists_routing x).val E w = v x fun o => w (ν o)) ∧
    HasGraphOn TaggedIndex (s + N * q ^ 50 + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) => y.2.elim 1 ((exists_routing x).wiringCode y.1) := by
  obtain ⟨τ, hTauFirst, hTauBalance⟩ := exists_balanced_row_permutation hF h1 h2 (by omega)
  have hw' : ∀ x, TaggedIndex x → IsTaggedContraction E (fun j => gateCoeffs x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => evaluation_preserved_by_row_perm (hw x hx) (τ x)
  have hc' : ∀ x, TaggedIndex x → #{p : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => buildWiring ν (internalSlotName fun j => tg x (τ x j)) (fun j => gateCoeffs x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 hTauFirst hc' h1 h2' h3⟩
  have ho := valid_internal_slot_enumeration (hw' x hx) (hc' x hx)
  exact ⟨buildWiring_isValid ho (hw' x hx) h4 (hTauBalance x), buildWiring_val ho (hw' x hx)⟩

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
  set W := cmFieldPropertiesProof 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => norm2 P.Frame2.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.Place2 × BinaryVector 𝓛.T' → LatticeExpression (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F, indicator2 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      DecodeBudget.Good P.σ component2 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.wireValue y (layoutOutputEquiv 𝓛 o)) =
      ∑ κ : Unit → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← indicator_mul, mul_assoc]
    rw [sum_indicator_injective_extend (0 : F) e e.injective (fun κ => indicator2 (DecodeBudget.Good P.σ component2 κ) * V κ fun o => 𝓛.wireValue y (layoutOutputEquiv 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [DecodeBudget.Good]
    exact .inl rfl
  have hWeightedKappaSum : (∑ y, L y * ∑ κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F, indicator2 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      DecodeBudget.Good P.σ component2 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.wireValue y (layoutOutputEquiv 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, hWeightedKappaSum]
  exact H

lemma volume2 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ LayoutSizeBound 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.GateIndex * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.GateIndex = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.BlockIndex) := by simp [LayeredLayout.GateIndex, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold LayoutSizeBound
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale + (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.BlockIndex) * (card 𝓛.WireIndex + card 𝓛.BoxRow) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.firstRadius + 𝓛.layoutScale + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.BlockIndex * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale + (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.BlockIndex) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (card 𝓛.WireIndex + card 𝓛.BoxRow) + 1)) := by ring
    omega

lemma power_bounds_of_budget {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have hQPos11 : 0 < q ^ 1030 := by positivity
  have hQPowOneLePowLarge : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at hQPowOneLePowLarge
  have hAMulQLeTwoPowT : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hQPowOneLePowLarge) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hAMulQLeTwoPowT
  have hQLeTwoPowT : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hAMulQLeTwoPowT
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma combined_cost_le_pow_1030 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have hQPos11 : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ hQPos11 (by norm_num)
  rw [pow_one] at p1
  have hqFiftyLeLarge : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ hQPos11 (by norm_num)
  have hqHundredLeLarge : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ hQPos11 (by norm_num)
  have hqOneLeTen : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ hQPos11 (by norm_num)
  rw [pow_one] at hqOneLeTen
  have hThousandLeQPowTen : 1000 ≤ q ^ 10 := le_trans hq hqOneLeTen
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have hNqFiftyLeLarge : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ hqFiftyLeLarge
  have hNqHundredLeLarge : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ hqHundredLeLarge
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hScaledThousandLeQPowTen : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ hThousandLeQPowTen
  omega

end LayoutEncoding
end
end AuxiliaryTheory.SignedSumProduct
