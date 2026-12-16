/- Reading edition
Preserves placement size under output renaming and channel embedding, and from
HasApproximateKeyMatching with size bounds constructs injective binary-label routing.
-/

module

public import P.Auxiliary.S.ShiftedPlacementKeyMultiplicityBounds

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

variable {J P P' C Kv AuxIndex4 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_eq_some_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma IsPartialInjection.rename (h : IsPartialInjection Ψ) : IsPartialInjection (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (rename_eq_some_iff ρ).1 e
  obtain ⟨p', e2, hImageEq⟩ := (rename_eq_some_iff ρ).1 e'
  exact h _ _ _ e1 (ρ.injective hImageEq ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma output_rename_apply (p : P) : routedValue2 (rename ρ Ψ) v (g, ρ p) = routedValue2 Ψ v (g, p) := action_congr_fiber fun _ => by simp [rename_eq_some_iff]
lemma output_rename_eq_zero {p' : P'} (h : ¬ ∃ p, ρ p = p') : routedValue2 (rename ρ Ψ) v (g, p') = 0 :=
  action_eq_zero_of_no_preimage fun _ e => h (((rename_eq_some_iff ρ).1 e).imp fun _ => And.right)
end

lemma HasInvariantPlacementSize.rename [Fintype P'] [Fintype C] [Fintype Kv] {Good : (BinaryVector T × J → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : HasInvariantPlacementSize Kv s Good Ψ) (ρ : P ↪ P') :
    HasInvariantPlacementSize Kv (s + card P' * (card C + card Kv)) Good fun c => rename ρ (Ψ c) := by
  have h1 := translated_comp_coordwise (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => DependsOnOneCoord.coord3 _
  have h2 := local_rules.loc (T := T) (indicator_forall fun i : P' × (C ⊕ Kv) => atom_relation (ι := (J ⊕ P') × (C ⊕ Kv))
    (DependsOnOneCoord.coord3 (.inr i.1, i.2)) (DependsOnOneCoord.coord3 (.inr i.1, i.2)) (DependsOnOneCoord.coord3 (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine translated_mono_congr (translated_mul h1 h2) (by simp) fun x => ?_
  simp only [prod_boolIndicator, indicator_mul, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine bool_indicator_congr (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (output_rename_apply ..), fun g p r n =>
    (H ..).trans (output_rename_eq_zero ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (output_rename_apply ..).symm
  · exact (H.2 g p r n).trans (output_rename_eq_zero ρ _ _ n).symm

lemma HasInvariantPlacementSize.has_size_of_channel_embedding [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {Good : (BinaryVector T × J → Option (Fin b) → F) → Prop}
    {Ψ : (BinaryVector T × J → Option (Fin b) → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : HasInvariantPlacementSize Kv s Good Ψ)
    (ε : AuxIndex4 ↪ I × Kv) : hasTranslationInvariantSize (card P * (b + 1) + card I * s) fun x : BinaryVector T → J × Fin b ⊕ (J ⊕ P) × AuxIndex4 → F =>
      indicator2 (Good (fun o => activeKey fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        routedValue2 (Ψ fun o => activeKey fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => translated_comp_coordwise (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × AuxIndex4) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => activeKey (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (DependsOnOneCoord.const 1) fun _ => DependsOnOneCoord.coord3 _, DependsOnOneCoord.coord3 _]
      · exact dependsOnOneCoord_extend ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine translated_mono_congr (hasTranslationInvariantSize_of_unique_extension (hasTranslationInvariantSize_forall h1) (fun x g j => routedValue2 (Ψ fun o => activeKey fun t => x o.1 (.inl (o.2, t)))
    (fun o => activeKey (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, action_eq_sum]

lemma exists_embedding_into_sum_fin {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : TripleExtendedIndex J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem exists_binary_label_routing {c₁ : ℕ} (hM : HasApproximateKeyMatching c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BinaryVector T × Fin B × Fin π → Fin b → F) → BinaryVector T × Fin B × Fin π → BinaryVector T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | binaryEncode (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, binaryEncode (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → binaryEncode (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (BinaryVector T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → LaurentPoly,
        hasTranslationInvariantSize (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BinaryVector T × Fin B × Fin π | binaryEncode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BinaryVector T × Fin B × Fin π, binaryEncode (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = indicator2 (∀ g p v, x g (.inr (.inr p, v)) = maskedPushforward (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := exists_wiring_construction hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, Good, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := exists_embedding_into_sum_fin (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : BinaryVector T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => activeKey (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => activeKey (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => activeKey (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k hLabelCountLe hLabelLtB => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k hLabelCountLe hLabelLtB
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (rename_eq_some_iff ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have hSuccLeFourthPow : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 hSuccLeFourthPow ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, local_rules.mono ((a3.rename ρ).has_size_of_channel_embedding ε) ?_, fun x hLabelCountLe hLabelLtB => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have hRoundedMulLe : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have hOneLeQSq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at hRoundedMulLe ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at hRoundedMulLe hOneLeQSq hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hOneLeQSq)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) hLabelCountLe hLabelLtB
    simp only [g, true_and, routedValue2, maskedPushforward, hψ _ t]

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
