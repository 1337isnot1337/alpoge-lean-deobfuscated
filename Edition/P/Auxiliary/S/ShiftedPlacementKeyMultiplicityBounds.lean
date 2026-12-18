/- Reading edition
Given approximate matching, q,B > 0, B ≤ 2^b, b ≤ T and qB·2^(⌊T/2⌋+3) ≤ Bπ ≤ 2^T, two shifted
sorts and replication route keys below B of multiplicity ≤ (π+1)2^T via bounded-size wiring.
-/

module

public import P.Auxiliary.S.ShiftedPlacementMultiplicityBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def ActiveKeysBounded (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → binaryEncode (fun t => c o (some t)) < B

lemma ActiveKeysBounded.leftOutputKeys {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : ActiveKeysBounded B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : IsPartialInjection Ψ) : ActiveKeysBounded B (leftOutputKeys Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := exists_preimage_of_output_eq_one e
  rw [output_eq_of_injective_placement hΨ c ho] at e ⊢
  exact h o e

lemma pred_count_equiv (σ : J ≃ J) (p : J → Prop) : predCount (fun s => p (σ s)) = predCount p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_pred_count_eq_prod_count {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, predCount (fun a => p (g, a)) = predCount p := by
  simp only [predCount, card_filter, Fintype.sum_prod_type]

def replicatedKey {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := activeKey (binaryDecode b s.1)

lemma replicated_key_count_ge {π : ℕ} {γ : Fin b → F} (h : binaryEncode γ < B) :
    π ≤ predCount fun s : Fin B × Fin π => replicatedKey b s = activeKey γ := by
  rw [← card_filter_eq_pred_count]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg activeKey (eq_binaryDecode_of_encode_eq rfl).symm⟩)

lemma active_key_injective {γ γ' : Fin b → F} (h : activeKey γ = activeKey γ') : γ = γ' := funext (eq_active_key_iff.1 h).2

section
variable {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def liftedRouting (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BinaryVector T) (c : BinaryVector T × J → Option (Fin b) → F) :
    BinaryVector T × J → Option (BinaryVector T × (J ⊕ J')) :=
  shiftPlacement d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma shift_placement_ne_none_of_active {k : BinaryVector T → J → Option (Fin b) → F} {c : BinaryVector T × J → Option (Fin b) → F}
    {φ : BinaryVector T → J → Option (J ⊕ J')} (h : ∀ g, IsKeyedRouting (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → BinaryVector T)
    (o : BinaryVector T × J) (e : c o none = 1) : shiftPlacement d φ o ≠ none := by
  simpa [shiftPlacement] using (h o.1).total o.2 e

lemma shifted_sorted_placement_bounds (h1 : ∀ k c, KeyMultiplicityBounds B q k c → Good k c) (h2 : ∀ k c, Good k c → IsKeyedRouting k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, HasContiguousFibers e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryVector T)
    {c : BinaryVector T × J → Option (Fin b) → F} (hc : ActiveKeysBounded B c) :
    (∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ IsPartialInjection (liftedRouting φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → liftedRouting φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * predCount (fun s => leftOutputKeys (liftedRouting φ σ (shift e m ι) c) c (g, s) = activeKey γ) ≤
      ∑ j ∈ range m, predCount (fun a => c (g - ι j, a) = activeKey γ) + m * m := by
  have g1 : ∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [pred_count_equiv _ fun a => c (g, a) = activeKey γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, IsPartialInjection.shiftPlacement fun g => (g2 g).inj, shift_placement_ne_none_of_active g2 _, fun γ g => ?_⟩
  exact (shifted_label_count_le e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => pred_count_equiv _ fun a => c (g - ι j, a) = activeKey γ))
end

abbrev TripleExtendedIndex (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem exists_wiring_construction {c₁ : ℕ} (hM : HasApproximateKeyMatching c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (Good : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → BinaryVector T × Fin B × Fin π →
        Option (BinaryVector T × TripleExtendedIndex (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | binaryEncode (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, binaryEncode (k o) < B) → Good (fun o => activeKey (k o)) ∧ IsPartialInjection (Ψ fun o => activeKey (k o)) ∧
          (∀ o, Ψ (fun o => activeKey (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => activeKey (k o)) o = some (g, .inl (.inl (.inl s))) → binaryEncode (k o) = s.1) ∧
      HasInvariantPlacementSize (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) Good Ψ := by
  obtain ⟨c, hS⟩ := exists_keyed_routing_with_overflow hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have hCardFinProd : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have hQLeProd : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have hSuccLeFourthPow : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, Good, φ, s1, -, hGoodOfBounds, hRoutingOfGood, hPlacement⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (hCardFinProd ▸ hQLeProd) (hCardFinProd ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (hCardFinProd.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, hSigmaAux⟩ := exists_grouping_perm_with_size_bound (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := exists_injective_shift_sums (show T / 2 + (T - T / 2) = T by omega)
  have hShiftComposeLeft := ((hPlacement.sorted hSigmaAux).shiftPlacement (shift e (2 ^ (T / 2)) ι₁)).composeLeft
    (((hPlacement.sorted hSigmaAux).shiftPlacement (shift e (2 ^ (T - T / 2)) ι₂)).composeLeft ((hPlacement.fix_target_keys (replicatedKey b)).shiftPlacement 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [hCardFinProd]; gcongr; omega), fun k hK hKeyLtB => ?_, hShiftComposeLeft.mono ?_⟩
  swap
  · simp only [hCardFinProd, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have hLeftScaledBound := Nat.mul_le_mul_left (B * π) a1
    have hRightScaledBound := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 hLeftScaledBound hRightScaledBound ⊢
    nlinarith
  have hActiveKeys : ActiveKeysBounded B fun o => activeKey (k o) := fun o _ => hKeyLtB o
  obtain ⟨g1, hFirstPlacement, t1, n1⟩ := shifted_sorted_placement_bounds hGoodOfBounds hRoutingOfGood hσ (Nat.two_pow_pos (T / 2)) ι₁ hActiveKeys
  have l1 := hActiveKeys.leftOutputKeys hFirstPlacement
  obtain ⟨g2, hSecondPlacement, t2, hSecondCountLe⟩ := shifted_sorted_placement_bounds hGoodOfBounds hRoutingOfGood hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have hSecondActiveKeys := l1.leftOutputKeys hSecondPlacement
  set Ψ₁ := liftedRouting φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => activeKey (k o)
  set x₁ := leftOutputKeys Ψ₁ fun o => activeKey (k o)
  set Ψ₂ := liftedRouting φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := leftOutputKeys Ψ₂ x₁
  have hThirdGood : ∀ g, Good (replicatedKey b) fun a => x₂ (g, a) := fun g => hGoodOfBounds _ _ ⟨fun a => hSecondActiveKeys (g, a), fun γ hγ => by
    have e0 : ∑ g, predCount (fun a => activeKey (k (g, a)) = activeKey γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_pred_count_eq_prod_count fun o => activeKey (k o) = activeKey γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← card_filter_eq_pred_count]
      exact (card_le_card fun o ho => by simpa using congrArg binaryEncode (active_key_injective (mem_filter.1 ho).2)).trans (hK ⟨_, hγ⟩)
    have e1 := two_shift_count_le (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (hSecondCountLe γ) g
    have e2 := replicated_key_count_ge (π := π) hγ
    have hRemainingPowLe : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hPowSumLe : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at hRemainingPowLe ⊢; omega
    rw [hCardFinProd]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have hThirdRouting := fun g => hRoutingOfGood _ _ (hThirdGood g)
  refine ⟨⟨g1, g2, hThirdGood⟩, hFirstPlacement.composeLeft (hSecondPlacement.composeLeft (IsPartialInjection.shiftPlacement fun g => (hThirdRouting g).inj)), fun o => compose_left_ne_none (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (output_eq_of_injective_placement hFirstPlacement _ hp) none
    exact compose_left_ne_none (t2 p a1) fun p' hp' => shift_placement_ne_none_of_active hThirdRouting _ _ ((congrFun (output_eq_of_injective_placement hSecondPlacement _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (compose_left_inl_iff.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (compose_left_inl_iff.1 h)
    have := ((output_eq_of_injective_placement hSecondPlacement x₁ hp').trans (output_eq_of_injective_placement hFirstPlacement _ hp)).symm.trans ((hThirdRouting p'.1).key _ _ (shift_placement_eq_some_iff.1 h).1).1
    rw [active_key_injective this, binaryEncode_binaryDecode (s.1.2.trans_le hb)]

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
