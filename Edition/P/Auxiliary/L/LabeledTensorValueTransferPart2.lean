/- Reading edition
Defines labeled tensors with injective labels and their values under weighted valuation
bounds. Proves value comparisons under label-compatible maps and computes the effect of
adjoining tagged copies of a finite type.
-/

module

public import P.Auxiliary.T.TaggedTensorWeightedValuePart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem weighted_value_le_of_pullback (φ : WeightedValuationBounds V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt := by
  have h : WeightedDegeneration S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (WeightedDegeneration.refl2 _ _).comap2 f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
  refine φ.weighted_value_le h0 fun n τ hp => φ.val_add_le_mul_weighted_value (WeightedDegeneration.coordinateSubmodule (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.scale2 n

structure LabeledTensor2 (V : Type) : Type 1 where
  U : Type
  X : Type
  [instFintypeU : Fintype U]
  [coordinateInstance : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] LabeledTensor2.instFintypeU LabeledTensor2.coordinateInstance

namespace LabeledTensor2
variable (N : LabeledTensor2 V)

def toTensor2 (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem tensor_at_label (u : N.U) : N.toTensor2 (N.l u) = N.c u := by
  rw [toTensor2, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem exists_label_of_tensor_ne_zero {z : V → N.X} (h : N.toTensor2 z ≠ 0) : ∃ u, z = N.l u := by
  rw [toTensor2] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, of_ite_zero_ne_zero hu⟩

variable {N} in
theorem to_tensor_ne_zero_of_coeff_ne_zero (h : ∃ u, N.c u ≠ 0) : N.toTensor2 ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.tensor_at_label u).symm.trans (congrFun h0 _))

def val (φ : WeightedValuationBounds V) (o : V) (w : N.X → ℝ) : ℝ := φ.weightedValue N.toTensor2 fun v a => if v = o then w a else 0

variable {N} {N' : LabeledTensor2 V} (φ : WeightedValuationBounds V) (o : V)

theorem val_le_add_of_weights (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.weighted_le_add_of_le (to_tensor_ne_zero_of_coeff_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := exists_label_of_tensor_ne_zero hx
  simpa using h u

private theorem embedding_injective_of_labels {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem val_le_of_label_map (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := embedding_injective_of_labels hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.weighted_le_of_int_map (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (to_tensor_ne_zero_of_coeff_ne_zero h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact ite_eq_of_iff (key x u)
    simp only [localApply, toTensor2, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := exists_label_of_tensor_ne_zero hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem val_eq_measure (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := embedding_injective_of_labels fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (val_le_of_label_map φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (val_le_of_label_map φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem val_eq_of_zero_off_range (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := embedding_injective_of_labels fun u u' v => (hl u u' v).1
  let N₀ : LabeledTensor2 V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.toTensor2 = N.toTensor2 := funext fun z => by
    unfold toTensor2
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [val_eq_measure φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.weightedValue T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem cat_labels_injective : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

def cat : LabeledTensor2 V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.cat_labels_injective b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem tagged_tensor_at_cat_label (p : (N.cat b ho m₀).U) :
    taggedTensor (fun _ => b) o S m₀ N.toTensor2 ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  dsimp only at hp
  simp only [taggedTensor, cat, tensor_at_label]
  split_ifs with h1 h2
  · rw [diagonalIndicator, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem cat_tensor_eq_tagged_tensor (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).toTensor2 x = taggedTensor (fun _ => b) o S m₀ N.toTensor2 x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [tensor_at_label, tagged_tensor_at_cat_label]
    rfl
  have h1 : (N.cat b ho m₀).toTensor2 x = 0 := by_contra fun h => hc (exists_label_of_tensor_ne_zero h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [taggedTensor] at hm
  obtain ⟨u, hu⟩ := exists_label_of_tensor_ne_zero (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with hNonneg6 hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact hNonneg6)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold diagonalIndicator at h2
    by_cases hWitness : v ∈ S
    · simpa [cat, hWitness] using (of_ite_zero_ne_zero h2) v hWitness o ho
    · simpa [cat, hWitness] using hx v hWitness (by rw [hxv v, hb u v, ← hxv o]; exact hNonneg6)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem val_cat (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := to_tensor_ne_zero_of_coeff_ne_zero h0
  obtain ⟨u₀, hu0⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.weightedValue (taggedTensor (fun _ => b) o S m₀ N.toTensor2) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (weighted_value_le_of_pullback φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_tensor_eq_tagged_tensor ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (to_tensor_ne_zero_of_coeff_ne_zero ⟨⟨(u₀, m₀), Or.inr rfl⟩, hu0⟩) fun _ _ => le_rfl)
      (φ.weighted_le_of_pullback (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (tagged_tensor_ne_zero hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := exists_label_of_tensor_ne_zero h
      intro v hWitness _
      simp [cat, hWitness]
    rw [cat_tensor_eq_tagged_tensor ho m₀ hb _ fun v hWitness hbv => by simp_all]
    simp only [taggedTensor]
    by_cases h : N.toTensor2 (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := exists_label_of_tensor_ne_zero h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, diagonalIndicator]
  refine e1.trans ((tagged_value_eq_shifted φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := exists_label_of_tensor_ne_zero hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.weightedValue N.toTensor2)
    (funext fun v => funext fun a => by by_cases hWitness : v = o <;> simp [hWitness])

end cat
end LabeledTensor2
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
