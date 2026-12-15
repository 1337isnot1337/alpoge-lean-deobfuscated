/- Reading edition
Defines stacking and tensor powers of weighted tensors, proving evaluation is additive
over stacks and scales linearly with powers, and that uniform bounds on shifted color
steps bound the evaluation.
-/

module

public import P.Auxiliary.F.ForwardStepEvaluationMonotonicityPart2
public import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor
open Flat (halfSupportIntegral)
variable (F : Flat) {a b : WeightedTensor}

theorem g_eq_half_support_integral {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [halfSupport_const, TensorValuation.g, F.preservesRelation2 _ _ fun u => hV.elim u, zero_div]
  · exact F.g_eq_half_support_integral y

theorem value_of_isEmpty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.eval3 F = a.w0 := by
  have hw : a.wt = 0 := funext hV.elim
  rw [eval3, hw, WeightedValuationBounds.weighted_zero_eq_val _ ha]
  simp [ofFlat, F.preservesRelation2 _ _ fun u => hV.elim u]

theorem mul_tensor_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem value_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).eval3 F = a.eval3 F + b.eval3 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (WeightedValuationBounds.weighted_le_of_pullback (ofFlat F.toTensorValuation (a.mul b).y) (T := tensor2 (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [tensor2, push, WeightedTensor.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (mul_tensor_ne_zero ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [WeightedTensor.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [WeightedTensor.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (WeightedValuationBounds.weighted_le_of_pullback (ofFlat F.toTensorValuation (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [WeightedTensor.mul, filter_eq'])
  have k := weighted_val_tensor F.toTensorValuation (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (weighted_val_push F.toTensorValuation Sum.inl ha (a.mul b).y a.wt)
    (weighted_val_push F.toTensorValuation Sum.inr hb (a.mul b).y b.wt))
  change _ = (ofFlat F.toTensorValuation a.y).weightedValue a.T a.wt + (ofFlat F.toTensorValuation b.y).weightedValue b.T b.wt at this
  have h0 : (a.mul b).w0 = a.w0 + b.w0 := rfl
  rw [eval3, eval3, eval3]
  linarith

open Classical in
@[reducible] def stack {M : Type} [Fintype M] (Y : M → WeightedTensor) : WeightedTensor where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  w0 := ∑ m, (Y m).w0

theorem upper_stack_stack {M : Type} [Fintype M] (Y : M → WeightedTensor) (z : ∀ p, (stack Y).X p) :
    (stack Y).UpperStack z = ∑ m, (Y m).UpperStack fun l => z ⟨m, l⟩ := by
  simp [UpperStack, Fintype.sum_sigma, sum_add_distrib]

theorem stack_tensor_ne_zero {M : Type} [Fintype M] {Y : M → WeightedTensor} (h : ∀ m, (Y m).T ≠ 0) :
    (stack Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem stack_reindex_step {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → WeightedTensor) :
    (stack Y).ForwardStep (stack fun m => Y (e m)) := by
  refine ForwardStep.of_predicate_reindex (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [upper_stack_stack, upper_stack_stack]
  exact (e.sum_comp fun m => (Y m).UpperStack fun l => z ⟨m, l⟩).ge

private def stackToMulVertex {M : Type} [Fintype M] (Y : Option M → WeightedTensor) :
    (stack Y).V → ((Y none).mul (stack fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def stackPointOfMul {M : Type} [Fintype M] (Y : Option M → WeightedTensor) :
    ∀ p, ((Y none).mul (stack fun m => Y (some m))).X (stackToMulVertex Y p) → (stack Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem value_stack_option {M : Type} [Fintype M] (Y : Option M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (stack Y).eval3 F = ((Y none).mul (stack fun m => Y (some m))).eval3 F := by
  refine le_antisymm (ForwardStep.value_le F ?_ (stack_tensor_ne_zero h))
    (ForwardStep.value_le F ?_ (mul_tensor_ne_zero (h none) (stack_tensor_ne_zero fun m => h (some m))))
  · refine ForwardStep.of_predicate_reindex (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (stack Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (stack fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [upper_stack_mul, upper_stack_stack, Fintype.sum_option]
      exact add_le_add le_rfl (upper_stack_stack (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine ForwardStep.of_predicate_reindex (stackToMulVertex Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (stackPointOfMul Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => stackPointOfMul Y ⟨o, l⟩ (z (stackToMulVertex Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [upper_stack_mul, upper_stack_stack Y, Fintype.sum_option]
      exact add_le_add le_rfl (upper_stack_stack _ _).le

theorem value_stack_eq_sum {M : Type} [Fintype M] (Y : M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (stack Y).eval3 F = ∑ m, (Y m).eval3 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → WeightedTensor, (∀ m, (Y m).T ≠ 0) → (stack Y).eval3 F = ∑ m, (Y m).eval3 F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := ForwardStep.value_le F (stack_reindex_step e Y) (stack_tensor_ne_zero h)
    have h2 := ForwardStep.value_le F (stack_reindex_step e.symm fun m => Y (e m)) (stack_tensor_ne_zero fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [value_of_isEmpty (a := stack Y) F ⟨fun p => p.1.elim⟩ (stack_tensor_ne_zero h)]
    simp
  · intro α _ ih Y h
    rw [value_stack_option F Y h, value_mul F (h none) (stack_tensor_ne_zero fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : WeightedTensor) (n : ℕ) : WeightedTensor where
  V := a.V
  X v := Fin n → a.X v
  T := scale2 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  w0 := n * a.w0

theorem value_pow_eq_mul (ha : a.T ≠ 0) (n : ℕ) : (pow a n).eval3 F = n * a.eval3 F := by
  simp only [eval3, pow, WeightedValuationBounds.weighted_tensorPow _ ha]
  ring

theorem pow_totalWeight_eq_sum (a : WeightedTensor) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).UpperStack z = ∑ i, a.UpperStack fun v => z v i := by
  simp only [UpperStack, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def component2 (a : WeightedTensor) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    WeightedTensor :=
  { pow a n with T := fun z => if left_independent_input_proof c (z u) = k then scale2 n a.T z else 0 }

theorem value_le_of_shifted_bounds (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (component2 a u c n k).T ≠ 0 → (component2 a u c n k).eval3 F ≤ n * s) : a.eval3 F ≤ s := by
  rw [eval3, ← le_sub_iff_add_le]
  refine WeightedValuationBounds.weighted_value_le _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := counts_eq_of_slice_ne_zero hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, left_independent_input_proof (fun x => x) (z v) = τ v) →
      left_independent_input_proof c (z u) = left_independent_input_proof c (z₀ u) :=
    fun z hz => count_eq_of_identity_count_eq c ((hz u).trans (hτ u).symm)
  generalize left_independent_input_proof c (z₀ u) = k at hk
  have key := WeightedValuationBounds.masked_pullback_le_weighted_value (ofFlat F.toTensorValuation a.y) (T := (component2 a u c n k).T) (n := 1)
    (wt := (component2 a u c n k).wt) (w := frequencyWeight a.wt τ) (fun _ x _ => x)
    (fun v x => left_independent_input_proof (fun x => x) x = τ v)
    (fun z hz => (slice_eq_pow_of_counts_eq _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (component2 a u c n k).T z).symm))
    (fun _ => slice_eq_zero_of_counts_ne _ _) (fun z hz => by rw [frequency_weight_eq_sum a.wt hz]; simp) hP
  have hL : (component2 a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [component2, hk z₀ hτ, slice_eq_pow_of_counts_eq _ _ hτ] using hz₀⟩
  have h0 : (component2 a u c n k).eval3 F = (ofFlat F.toTensorValuation a.y).weightedValue (component2 a u c n k).T (component2 a u c n k).wt +
    n * a.w0 := rfl
  rw [Nat.cast_one, one_mul] at key
  change (ofFlat F.toTensorValuation a.y).val (coordinateSubmodule (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end AuxiliaryTheory.PlanarValuation.StackedPowers
