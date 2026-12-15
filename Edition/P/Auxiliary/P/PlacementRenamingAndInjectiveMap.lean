/- Reading edition
Renames placement targets along embeddings while preserving injectivity and lifts
invariant placements to tensor form. Concludes with an injective map of keys into slots
plus padding, with an invariant representation of the push constraint.
-/

module
public import P.Auxiliary.K.KeyedPlacementDiscretization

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

variable {J P P' C Kv Slot2 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_eq_some_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma IsPartialInjection.rename (h : IsPartialInjection Ψ) : IsPartialInjection (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := rename_eq_some_iff ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := rename_eq_some_iff ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma output_rename_apply (p : P) : routedValue2 (rename ρ Ψ) v (g, ρ p) = routedValue2 Ψ v (g, p) := by
  refine action_congr_fiber fun o => ?_
  rw [rename_eq_some_iff]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma output_rename_eq_zero {p' : P'} (h : ¬ ∃ p, ρ p = p') : routedValue2 (rename ρ Ψ) v (g, p') = 0 :=
  action_eq_zero_of_no_preimage fun o e => h <| by obtain ⟨p, -, e⟩ := (rename_eq_some_iff ρ).1 e; exact ⟨p, e⟩
end

lemma HasInvariantPlacementSize.rename [Fintype P'] [Fintype C] [Fintype Kv] {Good : (BinaryVector T × J → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : HasInvariantPlacementSize Kv s Good Ψ) (ρ : P ↪ P') :
    HasInvariantPlacementSize Kv (s + card P' * (card C + card Kv)) Good fun c => rename ρ (Ψ c) := by
  have hA := local_rules.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.DependsOnOneCoord.coord3 _
  have hB : hasSizeBound (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      indicator2 (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.DependsOnOneCoord.coord3 (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    of_size_le (indicator_forall fun i => atom_relation (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine translated_mono_congr (local_rules.mul hA (local_rules.loc hB)) le_rfl fun x => ?_
  rw [← indicator_forall_eq_prod, ← bool_indicator_and]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, output_rename_apply],
    fun g i hi => by rw [H, output_rename_eq_zero _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, output_rename_apply]
  · rw [H.2 g (p', r) hp, output_rename_eq_zero _ _ _ hp]

private def placeAssignment (ε : Slot2 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × Slot2) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => act2 (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma lifted_coord_depends_on_one [Nonempty P] (ε : Slot2 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.DependsOnOneCoord fun y => placeAssignment (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.DependsOnOneCoord.coord3 _
  · exact dependsOnOneCoord_extend (ι := (J × Fin b ⊕ (J ⊕ P) × Slot2) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.DependsOnOneCoord.coord3 _
  · exact Comp.DependsOnOneCoord.coord3 _
  · exact dependsOnOneCoord_extend (ι := (J × Fin b ⊕ (J ⊕ P) × Slot2) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma HasInvariantPlacementSize.has_size_of_channel_embedding [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {Good : (BinaryVector T × J → Option (Fin b) → F) → Prop}
    {Ψ : (BinaryVector T × J → Option (Fin b) → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : HasInvariantPlacementSize Kv s Good Ψ)
    (ε : Slot2 ↪ I × Kv) : hasTranslationInvariantSize (card P * (b + 1) + card I * s) fun x : BinaryVector T → J × Fin b ⊕ (J ⊕ P) × Slot2 → F =>
      indicator2 (Good (fun o => act2 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        routedValue2 (Ψ fun o => act2 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have hLift := hasTranslationInvariantSize_forall (I := I) fun i => local_rules.comp (f := placeAssignment ε i) h (lifted_coord_depends_on_one ε i)
  refine translated_mono_congr (hasTranslationInvariantSize_of_unique_extension hLift (fun x g pt => routedValue2 (Ψ fun o => act2 fun t => x o.1 (.inl (o.2, t)))
    (fun o => act2 (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x hxMem => ?_) (by simp) fun _ => rfl
  simp only [placeAssignment, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : hxMem = _ := funext fun g => funext fun pt => by simpa [placeAssignment] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [placeAssignment, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, hvEq⟩ := hu
        simpa [placeAssignment, ← hvEq, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, maskedPushforward]

lemma exists_embedding_into_sum_fin {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : SegmentOutputs J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma action_eq_pushforward_getD {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : routedValue2 φ v p = maskedPushforward (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma place_size_le_mul_add {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (hDivMulLe4 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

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
  obtain ⟨c, hc⟩ := residue_zero_iff_exists_nsmul hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hBb hBetaT h5 hDepthExpLower h7 hAuxBound => ?_⟩
  obtain ⟨J', _, Good, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB hBb hBetaT h5 hDepthExpLower
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have hThreeCardLe : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := exists_embedding_into_sum_fin (J := Fin B × Fin π) hThreeCardLe
  let d : BinaryVector T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (BinaryVector T × Fin B × Fin π → Fin b → F) → BinaryVector T × Fin B × Fin π → BinaryVector T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => act2 (k o)) o).getD d
  have hsome : ∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | binaryEncode (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, binaryEncode (k o) < B) → ∀ o, rename ρ (Ψ fun o => act2 (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (rename_eq_some_iff ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, local_rules.mono ((hG.rename ρ).has_size_of_channel_embedding ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have hDivMulLe4 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have hOneLeQSq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact place_size_le_mul_add hAuxBound hbw hOneLeQSq hDivMulLe4
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have hEvalProp : ∀ (u : BinaryVector T × Fin B × Fin π → F) gp, routedValue2 (rename ρ (Ψ fun o => act2 fun t => x o.1 (.inl (o.2, t)))) u gp
          = maskedPushforward (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        action_eq_pushforward_getD (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [hEvalProp]
      exact congrArg indicator2 (propext (and_iff_right hk'.1))

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
