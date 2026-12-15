/- Reading edition
Combines a lifted pairing with consecutive rank pairs to construct a bit constant on
active keys that splits each prescribed active class within one of half.
-/

module

public import P.Auxiliary.L.LexicographicRanksAndAdjacentPairs
public import P.Auxiliary.A.AlternatingInvolutionColoring
public import P.Auxiliary.S.SignedReductionsAndSortingChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {J CodeBit Kg : Type} [Fintype J]

def liftedPartner (d : J → Bool ⊕ CodeBit → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def liftedRole (d : J → Bool ⊕ CodeBit → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def liftedKey (w : ℕ) (d : J → Bool ⊕ CodeBit → F) (z : J × Bool) : CodeBit ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then binaryDecode w (cond z.2 1 0) i else binaryDecode w (finiteIndex z.1 + 2) i

lemma lifted_key_role_pairing {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ CodeBit → F} {π : J → J} (h : isPairingInvolution d π) :
    SquareMatrix (liftedKey w d) (liftedRole d) (liftedPartner d π) := by
  have hDecodeInj : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => binaryDecode w a i) = (fun i => binaryDecode w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← binaryEncode_binaryDecode (ha.trans_le hw), show binaryDecode w a = binaryDecode w b from e, binaryEncode_binaryDecode (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := finiteIndex_lt_card i; have := finiteIndex_lt_card j; have := small a; have := small b
  simp only [liftedKey, liftedRole, liftedPartner, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [hDecodeInj _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [sameActiveKey, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, finiteIndex_injective.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma binary_tail_parity_pairing {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, binaryEncode (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    SquareMatrix (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, binaryEncode_succ, binaryEncode_succ, ← binaryEncode_injective.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma twice_color_class_card_le {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨hFirstCond, hSum8⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j hFirstCond).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j hSum8, hs, (hA j hFirstCond).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype CodeBit] [Fintype Kg]

def change_support_weight_bound (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype CodeBit] in
lemma encoded_class_eq_iff (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (i j : J) : binaryEncode (change_support_weight_bound c i) = binaryEncode (change_support_weight_bound c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [binaryEncode_injective.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [change_support_weight_bound]

def doubledIndex (z : J × Bool) : ℕ := cond z.2 (card J) 0 + finiteIndex z.1
lemma doubledIndex_injective : (doubledIndex : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := finiteIndex_lt_card i; have := finiteIndex_lt_card j
  cases a <;> cases b <;> simp only [doubledIndex, cond] at h
  exacts [by rw [finiteIndex_injective (show finiteIndex i = finiteIndex j by omega)], by omega, by omega, by rw [finiteIndex_injective (show finiteIndex i = finiteIndex j by omega)]]
lemma doubledIndex_lt_twice_card (z : J × Bool) : doubledIndex z < 2 * card J := by
  have := finiteIndex_lt_card z.1
  unfold doubledIndex
  cases z.2 <;> simp only [cond] <;> omega

lemma width_params_exist {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma balanced_bit_verification_size_bound {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, scaled_adjoint_product_nonneg (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) x / 2 =
      scaled_adjoint_product_nonneg (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) y / 2 ∧
      scaled_adjoint_product_nonneg (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) x % 2 ≠
      scaled_adjoint_product_nonneg (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) y % 2 ↔ y = ν c x) :
    SubmoduleModel (fun x : J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J → F => isPairingInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card CodeBit + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      homogeneous_vanish_of_generic (liftedPartner (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, representable_one, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (width_params_exist hIndexJ).1
  have hd : ∀ z : J × Bool, doubledIndex z < 2 ^ (σ + 2) := fun z => (doubledIndex_lt_twice_card z).trans (width_params_exist hIndexJ).1
  have f1 : hasPlainSizeBound _ fun x => indicator2 (∀ z, u x z (.inl false) = liftedRole (d x) z) := indicator_forall fun z =>
    atom_relation (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.coord3 _) (.coord3 _) (.coord3 _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := rank_check_plain_size_bound hX doubledIndex_injective hd (k := fun x z => change_support_weight_bound (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .coord3 _) fun _ _ => .coord3 _
  have hCombined3 := color_verification_size_bound hX (T := fun x => liftedKey (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.coord3 _, DependsOnOneCoord.map (Φ := (d · z.1 (.inl true))) (.coord3 _) fun a => if a = 1 then _ else _])
    (fun _ _ => .coord3 _) (fun _ => .coord3 _) (fun _ => .coord3 _) (fun _ => .coord3 _)
    (fun x => liftedPartner (d x) (π (c x))) fun x => ν (c x)
  have hConstraint : hasPlainSizeBound _ fun x : ι → F => indicator2 (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    indicator_forall fun j => atom_relation (.coord3 _) (.coord3 _) (.coord3 _) fun o a r => o = a + r
  refine (SubmoduleModel.elim ((SubmoduleModel.of_dist_le2 (indicator_and f1 f2) fun _ _ => .rfl).conj2 ((hCombined3.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).conj2 (SubmoduleModel.of_dist_le2 hConstraint fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (homogeneous_vanish_of_generic (liftedPartner (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (liftedRole (fun j k => x (.inl (j, .inl k))) t.1))
      (binaryDecode (σ + 2) (scaled_adjoint_product_nonneg (fun z => binaryEncode (change_support_weight_bound (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + doubledIndex z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact lifted_key_role_pairing (width_params_exist hIndexJ).2 h.1
  · exact binary_tail_parity_pairing h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card CodeBit = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (eq_binaryDecode_of_encode_eq (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => binaryEncode_binaryDecode ((rank_le_card _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma discretize {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J → F,
    hasGraphSizeBound (10 ^ 8 * card J * (card CodeBit + card Kg + σ + 1) ^ 3) t ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
      (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, congr_fun2 representable_one fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => inv2 fun j k => c (j, .inl k)
  choose ν hLowerBound2 hRLe hNuSq2 using fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => exists_key_preserving_rank_pairing (fun j => binaryEncode (change_support_weight_bound c j)) doubledIndex_injective
    (W := 2 ^ (σ + 2)) (fun z => (doubledIndex_lt_twice_card z).trans (width_params_exist hIndexJ).1) fun i j => by
      have := finiteIndex_lt_card i
      simp only [doubledIndex, cond]; omega
  have hOpp3 : hasPlainSizeBound _ fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => indicator2 (hasOppositePairs fun j k => c (j, .inl k)) :=
    congr_fun2 (reindex_vars (flagged_consistency_cost_bound (Kv := Empty) le_rfl hIndexJ le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [pairConsistencyIndicator]
  have combinedTensor := SubmoduleModel.total_layout_size_le (g := fun c j => homogeneous_vanish_of_generic (liftedPartner (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) hOpp3 ((balanced_bit_verification_size_bound hIndexJ π ν hLowerBound2).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, graph_size_mono combinedTensor ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card CodeBit = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := lifted_key_role_pairing (width_params_exist hIndexJ).2 (hπ c hc)
  have rho_inv_mul_rho := binary_tail_parity_pairing (w := σ + 1) (fun z => binaryEncode_binaryDecode ((rank_le_card _ z).trans_lt
    (by simpa [mul_comm] using (width_params_exist hIndexJ).1))) (hLowerBound2 c)
  have fl := color_flips_under_both_involutions m1.pairing_involutive m1.discriminant_ne_zero_of_adjoint rho_inv_mul_rho.pairing_involutive rho_inv_mul_rho.discriminant_ne_zero_of_adjoint
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [liftedPartner, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine twice_color_class_card_le (v := v - ρ) (Function.Involutive.injective rho_inv_mul_rho.pairing_involutive) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (encoded_class_eq_iff c _ _).1 (hRLe c (j, false))
      simpa only [this.1, this.2] using h
    · refine hNuSq2 c i j ((encoded_class_eq_iff c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
