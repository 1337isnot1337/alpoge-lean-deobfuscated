/- Reading edition
Extends assignments along injective index and name embeddings by zero, shows pair
consistency indicators are preserved, and derives exact reductions between consistency
products of different sizes.
-/

module
public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MainStep2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι κ A G Q J J' CodeBit AuxCodeBit Kv : Type} {T s : ℕ}

lemma pairConsistency_eq_of_embedding {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ AuxCodeBit) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : pairConsistencyIndicator y' = pairConsistencyIndicator y := by
  have := pair_indicator_eq_prod_of_embedding (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def extendAlongEmbeddings (e : J → J') (e' : CodeBit → AuxCodeBit) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : J' × ((Bool ⊕ AuxCodeBit) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : CodeBit → AuxCodeBit} {y y' : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F}
lemma extendAlongEmbeddings_apply (he : e.Injective) (hOneLeE4 : e'.Injective) (j t) :
    extendAlongEmbeddings e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap hOneLeE4).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_preimage_of_active {j} (h : extendAlongEmbeddings e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [extendAlongEmbeddings, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma extend_name_off_range_eq_zero {j} {k : AuxCodeBit} (hk : ¬ ∃ a, e' a = k) : extendAlongEmbeddings e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma extend_tags_eq_iff (he : e.Injective) (hOneLeE4 : e'.Injective) (i j) :
    (∀ k, extendAlongEmbeddings e e' y (e i, .inl (.inr k)) = extendAlongEmbeddings e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extendAlongEmbeddings_apply he hOneLeE4 i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (extendAlongEmbeddings_apply he hOneLeE4 j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (extendAlongEmbeddings_apply he hOneLeE4 i (.inl (.inr a))).trans ((h a).trans (extendAlongEmbeddings_apply he hOneLeE4 j (.inl (.inr a))).symm)
  · rw [extend_name_off_range_eq_zero hk, extend_name_off_range_eq_zero hk]
private lemma pairConsistency_extend_eq (he : e.Injective) (hOneLeE4 : e'.Injective) : pairConsistencyIndicator (extendAlongEmbeddings e e' y) = pairConsistencyIndicator y :=
  pairConsistency_eq_of_embedding he (fun _ h => exists_preimage_of_active h) (fun j b => extendAlongEmbeddings_apply he hOneLeE4 j (.inl (.inl b)))
    (fun j k => extendAlongEmbeddings_apply he hOneLeE4 j (.inr k)) (extend_tags_eq_iff he hOneLeE4)
end

lemma reduction_of_coordRemap {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, DependsOnOneCoord (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : ExactReduction 1 0 1 f g := by
  have hl : DependsOnOneCoord fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, indicator2 (x c (.inr ()) = 0), r, by simp,
    hasFamilySizeWithAdvice.compare_of_coordinate_dependence (atom_relation hl hl hl fun a _ _ => a = 0), fun x => IsSign.abelianProd fun _ => IsSign.indicator2 _, hr, fun x => ?_⟩
  have e : ∀ u : BinaryVector T → Unit → F, (∏ c, indicator2 (u c () = 0) : LaurentPoly) = indicator2 (u = 0) := fun u => by
    rw [prod_boolIndicator]
    exact bool_indicator_congr ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, sum_indicator_eq_mul_right, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype CodeBit] [Fintype AuxCodeBit]

lemma blockProduct_reduction_mono_card (hIndexJ : card J ≤ card J') (hK : card CodeBit ≤ card AuxCodeBit) :
    ExactReduction 1 0 1 (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q) (J := J') (CodeBit := AuxCodeBit) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hIndexJ
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine reduction_of_coordRemap (fun z (qp : Q × J' × ((Bool ⊕ AuxCodeBit) ⊕ Kv)) => extendAlongEmbeddings e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => dependsOnOneCoord_extend _ _ _) fun x => ?_
  simp only [flaggedConsistencyProduct, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (pairConsistency_extend_eq e.injective e'.injective).symm

lemma pairProduct_reduction_mono_card (hIndexJ : card J ≤ card J') :
    ExactReduction 1 0 1 (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv)) (globalFlaggedConsistency (J := J') (CodeBit := CodeBit) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hIndexJ
  refine reduction_of_coordRemap (fun z (p : J' × ((Bool ⊕ CodeBit) ⊕ Kv)) => extendAlongEmbeddings e id (fun p => z (.inl p)) p)
    (fun _ => dependsOnOneCoord_extend _ _ _) fun x => ?_
  simp only [globalFlaggedConsistency, Sum.elim_inl]
  symm
  refine pairConsistency_eq_of_embedding (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => extendAlongEmbeddings_apply (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => extendAlongEmbeddings_apply (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => extend_tags_eq_iff (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := exists_preimage_of_active (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def sliceAssignment (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma reduction_of_sum_prod_decomp [Fintype A] [Fintype G] {f : (ι → F) → LaurentPoly} {g : (κ → F) → LaurentPoly} {L : (ι ⊕ A → F) → LaurentPoly}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : hasSizeBound s L) (sg : ∀ x, IsSign (L x)) (hr : ∀ n k, DependsOnOneCoord (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    ExactReduction (card Q * s) 0 (card Q * card A) (fun x : BinaryVector T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BinaryVector T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (sliceAssignment q (z c)), fun w indexPair => r (sliceAssignment indexPair.1.1 w) indexPair.1.2 indexPair.2,
    by simp, hasFamilySizeWithAdvice.compare_of_coordinate_dependence (prod_uniform (Φ := fun q w => L (sliceAssignment q w)) fun q => congr_fun2 (reindex_vars hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sum_prod_pi (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sum_uncurry fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_pi]
    refine sum_congr rfl fun u _ => ?_
    simp only [sliceAssignment, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
