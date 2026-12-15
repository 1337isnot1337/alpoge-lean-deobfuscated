/- Reading edition
Defines families of setoids indexed by optional pairs and value contexts assembling
labeled tensors. Shows monotonicity of values, invariance under equivalences, and additive
logarithmic shifts when relations are refined by product coordinates.
-/

module

public import P.Auxiliary.L.LabeledTensorValueTransferPart2
public import P.Auxiliary.S.SchemeTensorsAndDimensionLimitsPart2

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev RelationFamily (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def relationVertex : Option (κ × E) → SchemeVertex E
  | none => .inl true
  | some q => .inr q.2

def vertexSetoid (R : RelationFamily κ E Ω) (i : κ) : SchemeVertex E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def stepIndex (r : ρ) (i : κ) : SchemeVertex E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def extendRelations (R : RelationFamily κ E Ω) (S : Finset (SchemeVertex E)) (M : Type) : RelationFamily κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (relationVertex q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem extend_relations_iff {R : RelationFamily κ E Ω} {S : Finset (SchemeVertex E)} {q} {a b : Ω × M} :
    extendRelations R S M q a b ↔ R q a.1 b.1 ∧ (relationVertex q ∈ S → a.2 = b.2) := Iff.rfl

theorem vertex_setoid_extend_iff {R : RelationFamily κ E Ω} {S : Finset (SchemeVertex E)} (ho : .inl false ∈ S) (i : κ)
    (p : SchemeVertex E) (a b : Ω × M) :
    vertexSetoid (extendRelations R S M) i p a b ↔ vertexSetoid R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure ValueContext (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : WeightedValuationBounds (SchemeVertex E)
  v : Matrix ρ κ ℤ
  P : LabeledTensor2 (SchemeVertex E)
  weight8 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace ValueContext
variable (C : ValueContext ρ κ E)

def indeterminateValues2 (R : RelationFamily κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → SchemeVertex E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (stepIndex r i p, {ω' | vertexSetoid R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem matrix_labels_eq_iff (R : RelationFamily κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : SchemeVertex E) :
    C.indeterminateValues2 R (.inl (r, i, ω)) p = C.indeterminateValues2 R (.inl (r', i', ω')) p ↔
      stepIndex r i p = stepIndex r' i' p ∧ vertexSetoid R i p ω ω' := by
  simp only [indeterminateValues2, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : vertexSetoid R i' p = vertexSetoid R i p := by rcases p with (_ | _) | _ <;> simp_all [vertexSetoid, stepIndex]
  rw [hs]
  set s := vertexSetoid R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem labels_injective (R : RelationFamily κ E Ω) : Function.Injective (C.indeterminateValues2 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.matrix_labels_eq_iff R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.matrix_labels_eq_iff R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def combinedTensor (R : RelationFamily κ E Ω) : LabeledTensor2 (SchemeVertex E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.indeterminateValues2 R
  inj := C.labels_injective R

def wt (R : RelationFamily κ E Ω) (β : κ → ℝ) : (C.combinedTensor R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.weight8

def relationValue (R : RelationFamily κ E Ω) (β : κ → ℝ) : ℝ := (C.combinedTensor R).val C.φ (.inl false) (C.wt R β)

theorem exists_nonzero_combined_coeff [Nonempty Ω] (R : RelationFamily κ E Ω) : ∃ u, (C.combinedTensor R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [combinedTensor]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem relation_value_le_add_of_weights [Nonempty Ω] (R : RelationFamily κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.relationValue R β ≤ C.relationValue R β' + c := by
  refine LabeledTensor2.val_le_add_of_weights _ _ (C.exists_nonzero_combined_coeff R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem relation_value_le_of_injection [Nonempty Ω'] {R' : RelationFamily κ E Ω'} {R : RelationFamily κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.relationValue R' β ≤ C.relationValue R β := by
  have hs : ∀ i p a b, vertexSetoid R i p (e a) (e b) → vertexSetoid R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine LabeledTensor2.val_le_of_label_map (N := C.combinedTensor R) (N' := C.combinedTensor R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.exists_nonzero_combined_coeff R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v hWitness
    · exact (C.matrix_labels_eq_iff R' r r' i i' a b v).2
        (((C.matrix_labels_eq_iff R r r' i i' (e a) (e b) v).1 hWitness).imp_right (hs _ _ _ _))
    all_goals simp_all [combinedTensor, indeterminateValues2]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.matrix_labels_eq_iff R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem relation_value_eq_of_equiv [Nonempty Ω'] {R' : RelationFamily κ E Ω'} {R : RelationFamily κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.relationValue R' β = C.relationValue R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.relation_value_le_of_injection e e.injective (fun q a b => (h q a b).1) β)
    (C.relation_value_le_of_injection e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem relation_value_extend [Nonempty Ω] [Fintype M] [Nonempty M] (R : RelationFamily κ E Ω) {S : Finset (SchemeVertex E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.relationValue (extendRelations R S M) β = C.relationValue R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.relationValue (extendRelations R S M) β =
      ((C.combinedTensor R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    LabeledTensor2.val_eq_measure _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.exists_nonzero_combined_coeff _)
      (by rintro (_ | _) <;> rfl)
  have h2 := LabeledTensor2.val_cat (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.exists_nonzero_combined_coeff R) (C.wt R β)
  rw [h1, h2]
  unfold relationValue
  refine le_antisymm ?_ ?_ <;>
    refine (LabeledTensor2.val_le_add_of_weights (c := 0) _ _ (C.exists_nonzero_combined_coeff R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [combinedTensor, wt, indeterminateValues2, stepIndex]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [combinedTensor, indeterminateValues2])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [LabeledTensor2.cat, combinedTensor, Sum.elim_inl, Prod.mk.injEq]
      rw [matrix_labels_eq_iff, matrix_labels_eq_iff, vertex_setoid_extend_iff ho]
      by_cases hWitness : v ∈ S <;> simp [hWitness, and_assoc]
    all_goals simp [LabeledTensor2.cat, combinedTensor, indeterminateValues2]

theorem relation_value_extend_family [Nonempty Ω] (R : RelationFamily κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (SchemeVertex E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : RelationFamily κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, relationVertex p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.relationValue R' β = C.relationValue R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.relation_value_eq_of_equiv (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.relation_value_eq_of_equiv e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (extendRelations R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      relation_value_extend _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, extend_relations_iff, Fin.forall_fin_succ, and_assoc]

end ValueContext
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
