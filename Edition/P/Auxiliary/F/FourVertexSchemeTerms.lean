/- Reading edition
Defines four-vertex schemes with masks, flags and signed monomial weights, expands their
products over inputs through combined masks, shows reencoding preserves terms, and bounds
the circuit cost of locally realizable schemes.
-/

module
public import P.Auxiliary.S.SignedMonomialGadgets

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

def shareChannel (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => sharedEdgeIndex v b = sharedEdgeIndex v' b
def maskedAgreement {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', shareChannel ch v v' → d v e = d v' e

structure Scheme2 (St E squareCoords Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → squareCoords → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace Scheme2
variable {St CodeState E squareCoords Y StepIndex complementDigitSum ι : Type} [Fintype E] [Fintype StepIndex] [Fintype squareCoords] (S : Scheme2 St E squareCoords Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : LaurentPoly :=
  ∑ d : Fin 4 → E → F, indicator2 (maskedAgreement (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def flagWeightsSatisfy (Q : squareCoords → ℕ → Prop) (st : StepIndex → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def evaluate [Fintype St] (i : ℕ) (Q : squareCoords → ℕ → Prop) (x : StepIndex → Fin 4 → Y → F) : LaurentPoly :=
  ∑ st : StepIndex → St, indicator2 (S.flagWeightsSatisfy Q st) * ∏ b, S.term i (st b) (x b)
def combinedMask (st : StepIndex → St) (ch : Option Bool) (p : StepIndex × E) : F := S.mask (st p.1) ch p.2
def vertexProduct (i : ℕ) (v : Fin 4) (st : StepIndex → St) (x : StepIndex → Y → F) (d : StepIndex × E → F) : LaurentPoly :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma wt_combined_mask (st : StepIndex → St) (ch) : wt (S.combinedMask st ch) = ∑ b, wt (S.mask (st b) ch) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma prod_terms_eq_sum_vertex_products (i : ℕ) (st : StepIndex → St) (x : StepIndex → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → StepIndex × E → F, indicator2 (maskedAgreement (S.combinedMask st) d) * ∏ v, S.vertexProduct i v st (x · v) (d v) := by
  let eqv : (StepIndex → Fin 4 → E → F) ≃ (Fin 4 → StepIndex × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sum_prod_pi (X := fun _ : StepIndex => Fin 4 → E → F)
    (fun b d => indicator2 (maskedAgreement (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, prod_boolIndicator, Finset.prod_comm]
  congr 1
  exact bool_indicator_congr ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def centeredMatrixOfCode (enc : St → CodeState) (dec : CodeState → St) : Scheme2 CodeState E squareCoords Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma reencode_term_eq_ite {enc : St → CodeState} {dec : CodeState → St} (i : ℕ) (c : CodeState) (x : Fin 4 → Y → F) :
    (S.centeredMatrixOfCode enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term centeredMatrixOfCode
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mono_zero_sign, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma generated_eq_of_state_encoding [Fintype St] [Fintype CodeState] {enc : St → CodeState} {dec : CodeState → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : StepIndex → Fin 4 → Y → F) : (S.centeredMatrixOfCode enc dec).evaluate i Q x = S.evaluate i Q x := by
  have hinj : Function.Injective fun st : StepIndex → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [reencode_term_eq_ite, hb, ↓reduceIte]), mul_zero]
  · simp only [reencode_term_eq_ite]
    simp only [flagWeightsSatisfy, centeredMatrixOfCode, Function.comp_apply, h, ↓reduceIte]

def packedVertexRule (S : Scheme2 (complementDigitSum → F) E squareCoords Y) (v : Fin 4) (y : complementDigitSum ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure LocallyRealizable (S : Scheme2 (complementDigitSum → F) E squareCoords Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, HasUnitMonomialCost V i (evalGraphClosure fun c => S.mask c ch)
  flag : HasUnitMonomialCost V i (evalGraphClosure S.flag)
  τ : ∀ v, HasUnitMonomialCost V i (S.packedVertexRule v)

lemma exists_universal_scheme_rule [Fintype complementDigitSum] [Fintype Y] (S : Scheme2 (complementDigitSum → F) E squareCoords Y) {a R : ℕ} (h1 : card complementDigitSum + card squareCoords ≤ a)
    (h2 : card complementDigitSum + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.Has2 i φ → S.LocallyRealizable V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → SignedMonomialTable :=
    Sum.elim (fun ch => { κ := complementDigitSum ⊕ E, ψ := evalGraphClosure fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := complementDigitSum ⊕ squareCoords, ψ := evalGraphClosure S.flag }) fun v => { κ := complementDigitSum ⊕ Y ⊕ E, ψ := S.packedVertexRule v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (complementDigitSum ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (complementDigitSum ⊕ squareCoords) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (complementDigitSum ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := graph_table_exponent_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := graph_table_exponent_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := exists_combined_monomial_table (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section Encoding
variable [V : Val] {S : Scheme2 (complementDigitSum → F) E squareCoords Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → StepIndex → complementDigitSum → F}

lemma flag_indicator_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) (Q : squareCoords → ℕ → Prop) :
    hasSizeBound (5000 * (card squareCoords + 1) * (card StepIndex + 1)) fun x => indicator2 (S.flagWeightsSatisfy Q (cd x)) := by
  refine of_size_le (congr_fun2 (auxiliary_substitute_graph_table (s := card squareCoords * (4000 * (card StepIndex + 1))) hS.flag hc
    (indicator_forall fun k => auxiliary_weight_predicate (a := fun z b => z (.inr (b, k))) (fun b => DependsOnOneCoord.coord3 _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma vertex_product_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) (v : Fin 4) {y : (ι → F) → StepIndex → Y → F}
    (hy : ∀ b k, DependsOnOneCoord (y · b k)) {d : (ι → F) → StepIndex × E → F} (hd : ∀ p, DependsOnOneCoord (d · p)) :
    hasSizeBound (card StepIndex) fun x => S.vertexProduct i v (cd x) (y x) (d x) := by
  refine of_size_le (congr_fun2 (prod_uniform fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma masked_agreement_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) {d : (ι → F) → Fin 4 → StepIndex × E → F}
    (hd : ∀ v p, DependsOnOneCoord (d · v p)) : hasSizeBound (3 * card StepIndex + 51 * card (StepIndex × E)) fun x => indicator2 (maskedAgreement (S.combinedMask (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, hasSizeBound (card (StepIndex × E) + (card StepIndex + card (StepIndex × E) * (4 * (4 * 1)))) fun x =>
      indicator2 (∀ (p : StepIndex × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → shareChannel ch v v' → d x v p = d x v' p) :=
    fun ch => auxiliary_substitute_graph_table (hS.mask ch) hc (indicator_forall fun p => indicator_forall fun v => indicator_forall fun v' =>
      atom_relation (DependsOnOneCoord.coord3 (Sum.inr p)) ((hd v p).reindex2 Sum.inl) ((hd v' p).reindex2 Sum.inl)
        fun a b c => a = 1 → shareChannel ch v v' → b = c)
  refine of_size_le (congr_fun2 (indicator_forall H) fun x => bool_indicator_congr ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma generated_size_bound [Fintype complementDigitSum] (hS : S.LocallyRealizable V i) (Q : squareCoords → ℕ → Prop) {y : (ι → F) → StepIndex → Fin 4 → Y → F}
    (hy : ∀ b v k, DependsOnOneCoord (y · b v k)) : hasSizeBound (card (StepIndex × complementDigitSum) + 5000 * (card squareCoords + 2) * (card StepIndex + 1) + 55 * card (StepIndex × E))
      fun x => S.evaluate i Q (y x) := by
  have inner := (masked_agreement_size_bound hS (cd := fun (z : (ι ⊕ StepIndex × complementDigitSum) ⊕ Fin 4 × StepIndex × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => DependsOnOneCoord.coord3 _) (d := fun z v p => z (.inr (v, p))) fun v p => DependsOnOneCoord.coord3 _).mul
    (prod_uniform fun v => vertex_product_size_bound hS (fun b k => DependsOnOneCoord.coord3 (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).reindex2 _)
      (d := fun z p => z (.inr (v, p))) fun p => DependsOnOneCoord.coord3 _)
  have top := sum_aux_vars ((flag_indicator_size_bound hS (cd := fun (z : ι ⊕ StepIndex × complementDigitSum → F) b k => z (.inr (b, k))) (fun b k => DependsOnOneCoord.coord3 _) Q).mul
    (sum_aux_vars inner))
  refine of_size_le (congr_fun2 top fun x => ?_) ?_
  · simp only [evaluate, prod_terms_eq_sum_vertex_products]
    refine (Fintype.sum_equiv (Equiv.curry StepIndex complementDigitSum F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (StepIndex × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end Encoding
end Scheme2
end IndexBounds
end
end AuxiliaryTheory.SignedSumProduct
