/- Reading edition
Establishes algebraic rules for signed monomials, defines unit monomial cost and
graph-closure indicators, and bounds gadgets for weight predicates and for sorted
extraction of active values.
-/

module
public import P.Auxiliary.F.FourVertexEqualityRepresentationPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace IndexBounds

lemma mono_eq_sign_mul_mono_one (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : LaurentPoly) * mono i (1, h) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma mono_zero_exponent (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : LaurentPoly) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma mono_zero_sign (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma mono_if_eq_indicator_mul (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = indicator2 p * mono i a := by
  by_cases hp : p <;> simp [hp, bool_indicator_of_true, bool_indicator_of_false, mono_zero_sign]

def HasUnitMonomialCost (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, DependsOnOneCoord (g · k)) → hasSizeBound 1 fun x => mono i (ψ (g x))

structure SignedMonomialTable where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] SignedMonomialTable.fin

lemma exists_combined_monomial_table {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → SignedMonomialTable) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.Has2 i φ → ∀ m, HasUnitMonomialCost V i (T m).ψ := by
  obtain ⟨embedding⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun embedding fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun embedding fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine congr_fun2 (hasSizeBound.of_has_mono (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (embedding m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact DependsOnOneCoord.const 0
    | right j => simpa [Fin.append_right] using DependsOnOneCoord.const (ι := ι) (embedding m j)
  · have hd : (Function.invFun embedding fun j => Fin.append (Function.extend (e m) (g x) 0) (embedding m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun embedding.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (embedding m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def evalGraphClosure {complementDigitSum E : Type} (f : (complementDigitSum → F) → E → F) (y : complementDigitSum ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma graph_table_exponent_zero {complementDigitSum E : Type} (f : (complementDigitSum → F) → E → F) (y : complementDigitSum ⊕ E → F) : (evalGraphClosure f y).2 = 0 := by
  unfold evalGraphClosure; split_ifs <;> rfl
lemma mono_graph_table_eq_indicator {complementDigitSum E : Type} (i : ℕ) (f : (complementDigitSum → F) → E → F) (c : complementDigitSum → F) (a : E → F) :
    mono i (evalGraphClosure f (Sum.elim c a)) = indicator2 (a = f c) := by
  by_cases h : a = f c <;> simp [evalGraphClosure, h, bool_indicator_of_true, bool_indicator_of_false, mono_zero_exponent]

variable [V : Val] {ι complementDigitSum E StepIndex J : Type} {s i : ℕ}

lemma auxiliary_substitute_graph_table [Nonempty ι] [Fintype StepIndex] [Fintype E] {f : (complementDigitSum → F) → E → F} (hf : HasUnitMonomialCost V i (evalGraphClosure f))
    {cd : (ι → F) → StepIndex → complementDigitSum → F} (hc : ∀ b k, DependsOnOneCoord (cd · b k)) {Φ : (ι ⊕ StepIndex × E → F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (card (StepIndex × E) + (card StepIndex + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : StepIndex, hasSizeBound 1 fun y : ι ⊕ StepIndex × E → F =>
      mono i (evalGraphClosure f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).reindex2 Sum.inl
      · simpa using DependsOnOneCoord.coord3 (Sum.inr (b, e) : ι ⊕ StepIndex × E))
  refine hasSizeBound.mono (sum_aux_vars ((prod_uniform hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => indicator2 (u = fun p : StepIndex × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (sum_indicator_eq_mul_right (fun p : StepIndex × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, mono_graph_table_eq_indicator, prod_boolIndicator]
  congr 1
  exact bool_indicator_congr ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma auxiliary_weight_predicate [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (Q : ℕ → Prop) :
    hasSizeBound (4000 * (card J + 1)) fun x => indicator2 (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, DependsOnOneCoord fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).reindex2 Sum.inl
  have hO : ∀ k : Fin (l + 1), DependsOnOneCoord fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => DependsOnOneCoord.coord3 _
  refine of_size_le (elim_unique_witness (indicator_and (weight_count_circuit hA hO) (circuit_comp_coords hO fun z => indicator2 (Q (binaryEncode z))))
    (fun x => binaryDecode (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨eq_binaryDecode_of_encode_eq e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [binaryEncode_binaryDecode hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma auxiliary_pack_active_values [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, DependsOnOneCoord (act · j)) (hWitness : ∀ j, DependsOnOneCoord (val · j))
    (ho : ∀ j, DependsOnOneCoord (out · j)) : hasSizeBound (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      indicator2 (∀ o, out x o = valueAtRank (act x · = 1) (val x) (ε o)) := by
  refine hasSizeBound.mono (compaction_rule ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => hWitness j) (fun i _ => ho _)) ?_ fun x => bool_indicator_congr ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [compact_apply_comm] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [compact_apply_comm] using H (ε.symm i)

omit V in
lemma packed_value_zero_of_weight_le [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : valueAtRank (a · = 1) v n = 0 := by
  exact compact_of_card_le (V₀ := Val.empty2) (by unfold wt at h; convert h)

omit V in
lemma packed_eq_iff_active_eq [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, valueAtRank (a · = 1) v (ε o) = valueAtRank (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@compact_congr Val.empty2 _ _ _ _ _ H]⟩
  have hr : growthRate (a · = 1) j < N :=
    lt_of_lt_of_le (rank_lt_card (V₀ := Val.empty2) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [compact_at_rank (V₀ := Val.empty2) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end IndexBounds
end
end AuxiliaryTheory.SignedSumProduct
