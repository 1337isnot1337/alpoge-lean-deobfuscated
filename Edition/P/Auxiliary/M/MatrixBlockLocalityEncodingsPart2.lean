/- Reading edition
Gives encoding and recovery criteria for locality between matrix blocks and arbitrary
structures, then applies them to block products of two families and to stacked powers of
one family.
-/

module

public import P.Auxiliary.C.ContractionExpectationMultiplicativityPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorExtension
open Compatibility
variable {A B ι : Type} [Fintype ι] {c : ι → Compatibility A} {e : Compatibility (ι × A)}

theorem loc_matrixBlock_of_encoding (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, ratIndicator (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.UpperStack (n i y) ≤ (c i).UpperStack y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (anchor2 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, anchor2 l i = anchor2 l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = anchor2 l i) :
    e.Loc (matrixBlock c) := by
  refine Loc.of_matrix_block_relations n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = anchor2 l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have hCompEq := (hbl l).elim (fun h0 => congrArg (anchor2 l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, hCompEq]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (copy_index_same y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        copy_index_ne y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hv
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((copy_index_same y l).symm.trans hv)
        exact hr _ y l
      · simp [copy_index_ne y hj l] at hv
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((copy_index_same y l').symm.trans (H _ hl'))

theorem matrixBlock_loc_of_recovery (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, ratIndicator (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).UpperStack y ≤ e.UpperStack (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (matrixBlock c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (matrixBlock c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = copyIndex c i y) : (matrixBlock c).Loc e := by
  refine Loc.of_finite_expansion (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (indicator_mem_of_local_forall (matrixBlock c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, matrix_block_tensor_expansion]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (rat_indicator_ne_zero_iff.1 h).trans (hn _ _)
    exact (upper_stack_copy_index y).trans_le (hw _ y)

theorem matrixBlock_loc_step_of_decoding (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, ratIndicator (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).UpperStack y ≤ e.UpperStack (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (matrixBlock c).Loc (e.component2 id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.component2 id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine matrixBlock_loc_of_recovery m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (upper_stack_shifted_step _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (eq_copy_index_iff _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((rat_indicator_and _ _).symm.trans
      (congrArg ratIndicator (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem zero_step_loc_of_index (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.component2 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.of_weighted_pullback (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => ratIndicator (x (.inr ()) = idx fun l => x (.inl l)))
    (DependsOnLabel.mem_hom_iff_intertwines (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (upper_stack_shifted_step _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg ratIndicator (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → Compatibility A) (a' : ι' → Compatibility B)

def blockProduct2 : Compatibility ((ι × ι') × A × B) :=
  ((matrixBlock a).mul (matrixBlock a')).comap2 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def copyProductIndex (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (blockProduct2 a a').X l :=
  Sum.rec (copyIndex a p.1 fun l => y (.inl l)) (copyIndex a' p.2 fun l => y (.inr l))

private def blockProductLabel : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (blockProduct2 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem blockProduct_tensor_eq_sum (ω x) : (blockProduct2 a a').T ω x =
    ∑ y, ratIndicator (x = copyProductIndex a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (matrix_block_tensor_expansion ..) (matrix_block_tensor_expansion ..)).trans
    ((sum_mul_sum_index_functions (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem upperStack_blockProduct_copy (p y) :
    (blockProduct2 a a').UpperStack (copyProductIndex a a' p y) = ((a p.1).mul (a' p.2)).UpperStack y :=
  (Compatibility.upper_stack_mul (matrixBlock a) (matrixBlock a') _).trans ((congrArg₂ (· + ·) (upper_stack_copy_index _) (upper_stack_copy_index _)).trans
    (Compatibility.upper_stack_mul _ _ y).symm)

private theorem blockProduct_label_eq (q) :
    (blockProduct2 a a').d (blockProductLabel a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem blockProduct_loc_matrixBlock : (blockProduct2 a a').Loc (matrixBlock fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine loc_matrixBlock_of_encoding (copyProductIndex a a') (blockProduct_tensor_eq_sum a a') (fun p y => (upperStack_blockProduct_copy a a' p y).le)
    (blockProductLabel a a') (blockProduct_label_eq a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact copy_index_same _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, copy_index_ne _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    copy_index_ne _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem matrixBlock_loc_blockProduct_step : (matrixBlock fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((blockProduct2 a a').component2 id Prod.fst (blockProduct2 a a').d) := by
  refine matrixBlock_loc_step_of_decoding (copyProductIndex a a') (blockProduct_tensor_eq_sum a a') (fun p y => (upperStack_blockProduct_copy a a' p y).ge)
    (blockProductLabel a a') (blockProduct_label_eq a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact copy_index_same _ l) (l₀ := .inl none) rfl

theorem zero_step_loc_blockProduct :
    ((blockProduct2 a a').component2 id Prod.fst fun _ : Unit => 0).Loc (blockProduct2 a a') :=
  zero_step_loc_of_index (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (exists_copy_index_of_tensor_ne_zero (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (exists_copy_index_of_tensor_ne_zero (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → Compatibility A)

def blockStack (P : Type) [Fintype P] : Compatibility ((P → ι) × (P → A)) :=
  (Compatibility.stack fun _ : P => matrixBlock a).comap2 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def blockStackCopy (f : P → ι) (y : ∀ l, (Compatibility.stack fun p => a (f p)).X l) : ∀ l, (blockStack a P).X l :=
  fun l => copyIndex a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem blockStack_tensor_eq_sum (ω : (P → ι) × (P → A)) (x) : (blockStack a P).T ω x =
    ∑ y, ratIndicator (x = blockStackCopy a ω.1 y) * (Compatibility.stack fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => matrix_block_tensor_expansion a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((rat_indicator_forall _).symm.trans (congrArg ratIndicator
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem upperStack_blockStack_copy (f : P → ι) (y) :
    (blockStack a P).UpperStack (blockStackCopy a f y) = (Compatibility.stack fun p => a (f p)).UpperStack y :=
  (Compatibility.upper_stack_stack (fun _ : P => matrixBlock a) (blockStackCopy a f y)).trans
    ((sum_congr rfl fun p _ => upper_stack_copy_index fun l => y ⟨p, l⟩).trans (Compatibility.upper_stack_stack _ y).symm)

theorem blockStack_loc_matrixBlock : (blockStack a P).Loc (matrixBlock fun f : P → ι => Compatibility.stack fun p => a (f p)) := by
  refine loc_matrixBlock_of_encoding (blockStackCopy a) (blockStack_tensor_eq_sum a) (fun f y => (upperStack_blockStack_copy a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => copy_index_same _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, copy_index_ne _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end AuxiliaryTheory.PlanarValuation.TensorExtension
