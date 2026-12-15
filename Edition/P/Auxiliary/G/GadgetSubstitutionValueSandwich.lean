/- Reading edition
Substitutes gadget configurations at a vertex according to its color and sandwiches the
resulting value between a reweighted original and a color copy extension, using
color-count restricted tensor powers.
-/

module

public import P.Auxiliary.S.StackedPowerCompatibleStates
public import P.Auxiliary.C.ColorCopyExtensionValueBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor
open Flat (halfSupportIntegral)
variable (F : Flat) (a : WeightedTensor) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem shiftedStep_tensor_ne_zero_imp {a : WeightedTensor} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (component2 a v₀ c n k).T z ≠ 0) : left_independent_input_proof c (z v₀) = k ∧ scale2 n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem shiftedStep_step_pow (n : ℕ) (k : M → ℕ) : (component2 a v₀ c n k).ForwardStep (pow a n) := by
  refine ForwardStep.of_predicate_reindex (a := component2 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, left_independent_input_proof c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (shiftedStep_tensor_ne_zero_imp hz).1

theorem shiftedStep_value_le (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (component2 a v₀ c n k).T ≠ 0) :
    (component2 a v₀ c n k).eval3 F ≤ n * a.eval3 F :=
  (ForwardStep.value_le F (shiftedStep_step_pow a v₀ c n k) h).trans_eq (value_pow_eq_mul F ha n)

theorem weight_addVertexWeight (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.addWeightAt v₀ g).UpperStack x = a.UpperStack x + g (x v₀) := by
  have : (a.addWeightAt v₀ g).UpperStack x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w0 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), UpperStack, add_right_comm]

variable [Fintype M]

theorem shiftedStep_value_addWeight (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (component2 a v₀ c n k).T ≠ 0) :
    (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k).eval3 F = (component2 a v₀ c n k).eval3 F + ∑ m, k m * g m := by
  classical
  have hNonzeroEval (z : ∀ v, Fin n → a.X v) (hz : (component2 a v₀ c n k).T z ≠ 0) :
      (pow (a.addWeightAt v₀ fun x => g (c x)) n).UpperStack z = (pow a n).UpperStack z + ∑ m, k m * g m := by
    refine (pow_totalWeight_eq_sum ..).trans <| (sum_congr rfl fun i _ => weight_addVertexWeight a v₀ _ _).trans ?_
    rw [sum_add_distrib, pow_totalWeight_eq_sum, sum_eq_sum_mul_count c (z v₀) g, (shiftedStep_tensor_ne_zero_imp hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k).ForwardStep ((component2 a v₀ c n k).up (∑ m, k m * g m)) :=
    ForwardStep.of_predicate_reindex (a := component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((hNonzeroEval z hz).trans (add_assoc ..)).le
  have h2 : ((component2 a v₀ c n k).up (∑ m, k m * g m)).ForwardStep (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k) :=
    ForwardStep.of_predicate_reindex (b := component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((hNonzeroEval z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (ForwardStep.value_le F h1 h) (ForwardStep.value_le F h2 h)).trans (add_assoc ..).symm

variable (Y : M → WeightedTensor)

theorem weight_attach (z : ∀ v, (a.attachFamily v₀ c Y).X v) : (a.attachFamily v₀ c Y).UpperStack z = a.UpperStack (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).w0 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.attachFamily v₀ c Y).UpperStack z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.attachFamily v₀ c Y).wt v (z v) + a.w0 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (weight_addVertexWeight a v₀ (fun x => (Y (c x)).w0) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v}

theorem pattern (hz : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(eval2 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ eval2 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := shiftedStep_tensor_ne_zero_imp hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [mem_fiber_iff]
  exact single_ne_none_iff (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(eval2 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, IsPaddedEmbedding (eval2 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem shiftedStep_substitute_tensor : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z =
    (component2 a v₀ c n k).T (fun v => z (.inl v)) * (stack fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_single_eq_stack_T Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem shiftedStep_substitute_weight : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).UpperStack z =
    (component2 a v₀ c n k).UpperStack (fun v => z (.inl v)) + (stack fun m => pow (Y m) (k m)).UpperStack ξ := by
  refine (pow_totalWeight_eq_sum (a.attachFamily v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => weight_attach a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (pow_totalWeight_eq_sum a n _).symm (sum_weights_eq_stack_weight Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem mul_stack_step_substitute :
    ((component2 a v₀ c n k).mul (stack fun m => pow (Y m) (k m))).ForwardStep (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v} (hz : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, IsPaddedEmbedding P h (z (.inr p)) ξ) :
      IsPaddedEmbedding (eval2 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = eval2 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.ne_none_iff_mem i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine ForwardStep.of_unique_match ⟨(a.attachFamily v₀ c Y).V, (a.attachFamily v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, IsPaddedEmbedding P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, IsPaddedEmbedding P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((shiftedStep_substitute_tensor _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((shiftedStep_substitute_weight _ hc).trans <| Eq.symm <| (upper_stack_mul ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.eq_of_compatible h2
  · have h : ∀ m, #(eval2 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (shiftedStep_tensor_ne_zero_imp (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_compatible_extension (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (shiftedStep_substitute_tensor (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def gadgetCopyConfig : WeightedTensor := a.diagonalColorTensor v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem gadgetCopy_coord_eq_color {x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v}
    (hx : (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (shiftedStep_tensor_ne_zero_imp hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem gadgetCopy_shiftedStep_tensor {x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T x = (component2 a v₀ c n k).T fun v => x (.inl v) := by
  have h : scale2 n (gadgetCopyConfig a v₀ c Y).T x = scale2 n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem gadgetCopy_shiftedStep_weight (x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v) :
    (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).UpperStack x = (component2 a v₀ c n k).UpperStack fun v => x (.inl v) := by
  classical
  exact (pow_totalWeight_eq_sum _ n x).trans ((sum_congr rfl fun i _ => upper_stack_attach_copies ..).trans (pow_totalWeight_eq_sum a n _).symm)

theorem substitute_step_gadgetCopy_mul : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).ForwardStep
    ((component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).mul (stack fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v} {x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v}
      (hx : (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, IsPaddedEmbedding (eval2 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, IsPaddedEmbedding (eval2 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [gadgetCopy_coord_eq_color hx, e] at hξ
  refine ForwardStep.of_unique_match ⟨(a.attachFamily v₀ c Y).V, (a.attachFamily v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, IsPaddedEmbedding (eval2 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, IsPaddedEmbedding (eval2 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, IsPaddedEmbedding (eval2 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(eval2 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (left_independent_input_proof c) (hA (.inl v₀))).symm.trans (shiftedStep_tensor_ne_zero_imp h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(shiftedStep_substitute_tensor h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (gadgetCopy_shiftedStep_tensor (gadgetCopy_coord_eq_color h0)).trans (congrArg _ e),
      ((shiftedStep_substitute_weight h hc).trans <| Eq.symm <| (upper_stack_mul ..).trans <| congrArg (· + _) <|
        (gadgetCopy_shiftedStep_weight ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (gadgetCopy_coord_eq_color (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (gadgetCopy_coord_eq_color (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.values_unique
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_compatible_values (h p.1) (hp p)
    let x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((shiftedStep_substitute_tensor h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (gadgetCopy_shiftedStep_tensor (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem stack_pow_tensor_ne_zero : (stack fun m => pow (Y m) (k m)).T ≠ 0 := stack_tensor_ne_zero fun m => tensorPow_ne_zero (hY m) _

theorem value_stack_pow : (stack fun m => pow (Y m) (k m)).eval3 F = ∑ m, k m * (Y m).eval3 F :=
  (value_stack_eq_sum F _ fun m => tensorPow_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => value_pow_eq_mul F (hY m) _)

include ha

theorem substitute_tensor_ne_zero : (a.attachFamily v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (single_eq (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem addWeight_value_le_substitute : (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F).eval3 F ≤ (a.attachFamily v₀ c Y).eval3 F := by
  refine value_le_of_shifted_bounds F (a := a.addWeightAt v₀ fun x => (Y (c x)).eval3 F) ha v₀ c fun n k h => ?_
  have h0 := mul_tensor_ne_zero (a := component2 a v₀ c n k) h (stack_pow_tensor_ne_zero k hY)
  have hs := mul_stack_step_substitute a v₀ c Y n k
  have h1 := (ForwardStep.value_le F hs h0).trans (shiftedStep_value_le F _ _ _ (substitute_tensor_ne_zero v₀ c ha hY) (ForwardStep.ne_zero_of_ne_zero hs h0))
  rw [value_mul F (a := component2 a v₀ c n k) h (stack_pow_tensor_ne_zero k hY), value_stack_pow F k hY] at h1
  exact (shiftedStep_value_addWeight F a v₀ c (fun m => (Y m).eval3 F) h).trans_le h1

theorem substitute_value_le_gadgetCopy :
    (a.attachFamily v₀ c Y).eval3 F ≤ ((gadgetCopyConfig a v₀ c Y).addWeightAt (.inl v₀) fun x => (Y (c x)).eval3 F).eval3 F := by
  have hB : (gadgetCopyConfig a v₀ c Y).T ≠ 0 := by
    classical
    exact ForwardStep.ne_zero_of_ne_zero (step_to_copyExtension ..) ha
  refine value_le_of_shifted_bounds F (substitute_tensor_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := substitute_step_gadgetCopy_mul a v₀ c Y n k
  have h0 : (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    ForwardStep.ne_zero_of_ne_zero hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := ForwardStep.value_le F hs h
  rw [value_mul F h0 (stack_pow_tensor_ne_zero k hY), value_stack_pow F k hY] at h1
  exact (h1.trans_eq (shiftedStep_value_addWeight F _ _ _ (fun m => (Y m).eval3 F) h0).symm).trans
    (shiftedStep_value_le F ((gadgetCopyConfig a v₀ c Y).addWeightAt (.inl v₀) fun x => (Y (c x)).eval3 F) (.inl v₀) c hB h0)

omit ha hY in
theorem copy_addWeight_comm_step {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.diagonalColorTensor v₀ c q).addWeightAt (.inl v₀) g).ForwardStep ((a.addWeightAt v₀ g).diagonalColorTensor v₀ c q) :=
  ForwardStep.of_predicate_reindex (a := (a.diagonalColorTensor v₀ c q).addWeightAt (.inl v₀) g) (b := (a.addWeightAt v₀ g).diagonalColorTensor v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((weight_addVertexWeight ..).trans <| Eq.symm <| (upper_stack_attach_copies (a.addWeightAt v₀ g) v₀ c q z).trans <| (weight_addVertexWeight ..).trans <|
      congrArg (· + _) (upper_stack_attach_copies a v₀ c q z).symm).le

end AuxiliaryTheory.PlanarValuation.StackedPowers
