/- Reading edition
Builds translation-invariant representations of the loss weight evaluated on binary
encodings and extends them to signed monomial-cost kernels. Transfers family size bounds
with advice through multiplication by a fixed monomial and admissible multiplicity
extraction.
-/

module
public import P.Auxiliary.I.InvariantSizeClosureAndPrefixSums
public import P.Auxiliary.B.BinaryThresholdIndicatorSizes
public import P.Auxiliary.P.PrefixTotalsAndLossWeight

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Encoder
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma exists_loss_weight_rep (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (hd : ∀ i, DependsOnOneCoord (ad · i)) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, binaryEncode (y (x g) c) ≤ m) →
        Θ x = prefixWeight2 H D vr fun g c => binaryEncode (y (x g) c) := by
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, DependsOnOneCoord fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).reindex2 _
  have ho : ∀ j k, DependsOnOneCoord fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.DependsOnOneCoord.coord3 _
  have hd' : ∀ i, DependsOnOneCoord fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).reindex2 _
  have hB : card (BinaryVector T) = 2 ^ T := by simp [BinaryVector]
  have hoff : ∀ j, prefixTotal vr (fun (_ : BinaryVector T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using prefix_total_le vr (n := fun (_ : BinaryVector T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨hLastSpec, h3, hLastBound⟩ := exists_invariant_difference_power (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := prefixTotal vr (fun (_ : BinaryVector T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := invariant_size_binary_prefix_totals (T := T) vr hy' ho
  have h2 := invariant_size_forall_rows (T := T) (indicator_forall fun j => auxiliary_space_binary_interval (fun k => ho j k) (H 0)
    (prefixTotal vr (fun (_ : BinaryVector T) _ => D) j) (H j))
  refine ⟨_, translated_mono_congr (translated_sum_aux (translated_mul (translated_mul h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : BinaryVector T → C → ℕ := fun g c => binaryEncode (y (x g) c) with hn
    have hN : ∀ j, prefixTotal vr n j < 2 ^ w := fun j => by
      have := prefix_total_le vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let localView : BinaryVector T → Fin (r + 1) × Fin w → F := fun _ q => binaryDecode w (prefixTotal vr n q.1) q.2
    have hBinaryEncodeEq : ∀ g j, binaryEncode (fun k => localView g (j, k)) = prefixTotal vr n j := fun g j => binaryEncode_binaryDecode (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single localView (fun b _ hb => ?_) (by simp)]
    · rw [bool_indicator_of_true (fun j g => by rw [hBinaryEncodeEq g]; rfl), one_mul]
      by_cases hW : WithinPrefixBounds H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [bool_indicator_of_true (fun g j => by rw [hBinaryEncodeEq g]; exact hW j), one_mul,
          hLastBound _ (prefixTotal vr n (Fin.last r)) (fun g => hx g) (fun g => hBinaryEncodeEq g _) (by omega) (by rw [h0] at hl; omega)]
        simp [prefixWeight2, hW]
      · rw [bool_indicator_of_false (fun h => hW fun j => by simpa [hBinaryEncodeEq] using h 0 j), zero_mul]
        simp [prefixWeight2, hW]
    · rw [bool_indicator_of_false, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (binaryEncode_injective ((hP q.1 g).trans (hBinaryEncodeEq g q.1).symm)) q.2

structure SignedClauseFamily (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  sg_has_size : ∀ c, hasPlainSizeBound 1 fun x => (sg c x : LaurentPoly)
  nb_has_size : ∀ c k, hasPlainSizeBound 1 fun x : R ⊕ Unit → F => indicator2 (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  nb_size_le : ∀ c x, binaryEncode (nb c x) ≤ m

lemma exists_signed_loss_weight_rep (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : SignedClauseFamily C R (r + 1) v m) (arg : C → R → BinaryVector T × ι) (ad : Fin T → ι) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          prefixWeight2 H D K.var fun g c => binaryEncode (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : LaurentPoly) := by
  classical
  have hy : ∀ c i, DependsOnOneCoord fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.DependsOnOneCoord.coord3 _
  have hd : ∀ i, DependsOnOneCoord fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.DependsOnOneCoord.coord3 _
  obtain ⟨lossWeight2, hWeightSpec, em⟩ := exists_loss_weight_rep (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : hasSizeBound (card C * (card (Fin v) * 1)) fun q : BinaryVector T × (ι ⊕ C × Fin v) → F =>
      indicator2 (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    indicator_forall fun c => indicator_forall fun k => congr_fun2 (reindex_vars (hasSizeBound.lift (K.nb_has_size c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : hasSizeBound (card C * 1) fun q : BinaryVector T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : LaurentPoly) :=
    prod_uniform fun c => reindex_vars (hasSizeBound.lift (K.sg_has_size c)) (arg c)
  refine ⟨_, translated_mono_congr (translated_mul (translated_product_of_local hs) (translated_sum_aux (translated_mul (invariant_size_forall_translates hc) hWeightSpec))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let localView : BinaryVector T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single localView (fun b _ hb => ?_) (by simp)]
    · rw [bool_indicator_of_true (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.nb_size_le c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [bool_indicator_of_false, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

omit [Val] [Fintype C] in
def SignedClauseFamily.comap2 {C' : Type} (K : SignedClauseFamily C R r v m) (f : C' → C) : SignedClauseFamily C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.sg_has_size _, fun _ => K.nb_has_size _,
    fun _ => K.nb_size_le _⟩

omit [Val] in
theorem exists_integer_family_with_advice {V : Val} {s α : ℕ} {I : Type} {Φ : I → (BinaryVector T → ι → F) → LaurentPoly} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : SignedClauseFamily (@LocalRelation V) (@RelationInput V) (r + 1) v m) (hK : ∀ f x, @LocalRelation.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((binaryEncode (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @hasFamilySizeWithAdvice V _ _ _ s α Φ) : ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ,
      @hasFamilySizeWithAdvice Val.empty2 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : LaurentPoly)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * frameEval H (r + 1) (monomialOf (Finsupp.single 0 (H 0)) * Φ i x) := by
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, relationIndex, _, _, arg, rel, hA, hCardBound, hΘ⟩, hd⟩ := h
  have hCardMulPowLt : 2 ^ T * (card relationIndex * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCardBound)) hm
  obtain ⟨weightRep, hWeightRep, hSignedLoss⟩ := @exists_signed_loss_weight_rep Val.empty2 (((E ⊕ Fin T) ⊕ ι) ⊕ A) relationIndex (@RelationInput V) _ T r v w m D h₀ H hH h0 hw hCardMulPowLt hD
    (K.comap2 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : BinaryVector T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      prefixWeight2 H D (fun c => K.var (rel c)) fun g c => binaryEncode (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : BinaryVector T → A → F, weightRep fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @translated_mono_congr Val.empty2 _ _ _ _ _ _ (@translated_sum_aux Val.empty2 _ _ _ A _ _ hWeightRep) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) hCardBound
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hSignedLoss _ fun g j => rfl]
    simp only [key, SignedClauseFamily.comap2]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, frameEval, weightedEval_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← frameEval, scaled_monomial_count_eq_loss_weight hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end AuxiliaryTheory.SignedSumProduct.Encoder
