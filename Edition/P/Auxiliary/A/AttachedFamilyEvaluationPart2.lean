/- Reading edition
Relates shifted powers of a tensor with attached color-indexed families to products of
stacked powers, proving the attached evaluation lies between weight-shifted evaluations of
the base tensor and its gadget copy.
-/

module

public import P.Auxiliary.S.StackedPowerCompatibleFibersPart2
public import P.Auxiliary.D.DiagonalColorCopyBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor
open Flat (halfSupportIntegral)
variable (F : Flat) (a : WeightedTensor) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem shiftedStep_tensor_ne_zero_imp {a : WeightedTensor} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (component2 a v₀ c n k).T z ≠ 0) : left_independent_input_proof c (z v₀) = k ∧ scale2 n a.T z ≠ 0 :=
        by
  dsimp only [component2] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem shiftedStep_value_le (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (component2 a v₀ c n k).T ≠ 0) :
    (component2 a v₀ c n k).eval3 F ≤ n * a.eval3 F :=
  (ForwardStep.value_le F (ForwardStep.of_predicate_reindex (a := component2 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, left_independent_input_proof c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v hVEq => by subst v; exact (shiftedStep_tensor_ne_zero_imp hz).1) fun _ _ => le_rfl) h).trans (value_pow_eq_mul F
        ha n).le

theorem weight_addVertexWeight (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.addWeightAt v₀ g).UpperStack x = a.UpperStack x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w0 = ∑ v, a.wt v (x v) +
      a.w0 + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem shiftedStep_value_addWeight (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (component2 a v₀ c n k).T ≠ 0) :
    (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k).eval3 F = (component2 a v₀ c n k).eval3 F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (component2 a v₀ c n k).T z ≠ 0) :
      (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k).UpperStack z = ((component2 a v₀ c n k).up (∑ m, k m * g
          m)).UpperStack z := by
    rw [show ((component2 a v₀ c n k).up _).UpperStack z = (pow a n).UpperStack z + _ from (add_assoc _ _ _).symm]
    change (pow (a.addWeightAt v₀ fun x => g (c x)) n).UpperStack z = _
    rw [pow_totalWeight_eq_sum]
    refine (pow_totalWeight_eq_sum (a.addWeightAt v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => weight_addVertexWeight a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, sum_eq_sum_mul_count c (z v₀) g, (shiftedStep_tensor_ne_zero_imp hz).1]
    simp only [mul_comm]
  have s₁ : (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n k).ForwardStep ((component2 a v₀ c n k).up (∑ m, k m * g
      m)) :=
    ForwardStep.of_predicate_reindex id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((component2 a v₀ c n k).up (∑ m, k m * g m)).ForwardStep (component2 (a.addWeightAt v₀ fun x => g (c x)) v₀ c n
      k) :=
    ForwardStep.of_predicate_reindex id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((ForwardStep.value_le F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (ForwardStep.value_le F s₂ h))

variable (Y : M → WeightedTensor)

theorem weight_attach (z : ∀ v, (a.attachFamily v₀ c Y).X v) : (a.attachFamily v₀ c Y).UpperStack z =
    a.UpperStack (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).w0 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := weight_addVertexWeight a v₀ (fun x => (Y (c x)).w0) fun v => z (.inl v)
  refine (congrArg (· + a.w0) (Fintype.sum_sum_type fun v => (a.attachFamily v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v}

theorem pattern (hz : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(eval2 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ eval2 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := shiftedStep_tensor_ne_zero_imp hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (single_ne_none_iff (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (mem_fiber_iff (ω := fun i => c (z (.inl v₀) i))).symm

private theorem stacked_power_congr {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : IsPaddedEmbedding P h η ξ) : IsPaddedEmbedding P' h' η ξ := by
  subst e; exact hc

private theorem eq_of_shift_ne_zero (hz : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : IsPaddedEmbedding P hP (z (.inr p)) ξ) : P = eval2 ω p.1 := by
  ext i
  exact (hc.ne_none_iff_mem i).symm.trans (((pattern hz).2 p i).trans (by simp only [mem_fiber_iff, hω]))

variable (h : ∀ m, #(eval2 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, IsPaddedEmbedding (eval2 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem shiftedStep_substitute_tensor : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).T z =
    (component2 a v₀ c n k).T (fun v => z (.inl v)) * (stack fun m => pow (Y m) (k m)).T ξ := by
  have hk : left_independent_input_proof c (z (.inl v₀)) = k := funext h
  simp only [scale2, ite_eq_left hk, WeightedTensor.attachFamily, prod_mul_distrib]
  congr 1
  exact prod_single_eq_stack_T Y h hc

theorem shiftedStep_substitute_weight : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).UpperStack z =
    (component2 a v₀ c n k).UpperStack (fun v => z (.inl v)) + (stack fun m => pow (Y m) (k m)).UpperStack ξ := by
  refine (pow_totalWeight_eq_sum (a.attachFamily v₀ c Y) n z).trans ((sum_congr rfl fun i _ => weight_attach a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (pow_totalWeight_eq_sum a n _).symm (sum_weights_eq_stack_weight Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem mul_stack_step_substitute :
    ((component2 a v₀ c n k).mul (stack fun m => pow (Y m) (k m))).ForwardStep (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n
        k) := by
  refine ForwardStep.of_unique_match ⟨(a.attachFamily v₀ c Y).V, (a.attachFamily v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, IsPaddedEmbedding P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : IsPaddedEmbedding (eval2 (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact stacked_power_congr (eq_of_shift_ne_zero hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [shiftedStep_substitute_tensor _ hc, shiftedStep_substitute_weight _ hc, e, upper_stack_mul]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := eq_of_shift_ne_zero (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := eq_of_shift_ne_zero (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.eq_of_compatible hc₂
  · intro x hx
    have hk : ∀ m, #(eval2 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (shiftedStep_tensor_ne_zero_imp (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_compatible_extension (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.attachFamily v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [shiftedStep_substitute_tensor (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def gadgetCopyConfig : WeightedTensor := a.diagonalColorTensor v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem gadgetCopy_coord_eq_color {x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v}
    (hx : (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra hNonzero
  exact prod_ne_zero_iff.1 (shiftedStep_tensor_ne_zero_imp hx).2 i (mem_univ _) (ite_eq_right fun h' => hNonzero (h' p))

variable {a v₀ c Y n k} in
theorem gadgetCopy_shiftedStep_tensor {x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).T x = (component2 a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [component2]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem gadgetCopy_shiftedStep_weight (x : ∀ v, Fin n → (gadgetCopyConfig a v₀ c Y).X v) :
    (component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).UpperStack x = (component2 a v₀ c n k).UpperStack fun v => x (.inl v) :=
  (pow_totalWeight_eq_sum (gadgetCopyConfig a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => upper_stack_attach_copies a v₀ c _ _).trans
    (pow_totalWeight_eq_sum a n _).symm)

theorem substitute_step_gadgetCopy_mul : (component2 (a.attachFamily v₀ c Y) (.inl v₀) c n k).ForwardStep
    ((component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).mul (stack fun m => pow (Y m) (k m))) := by
  refine ForwardStep.of_unique_match ⟨(a.attachFamily v₀ c Y).V, (a.attachFamily v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, IsPaddedEmbedding (eval2 (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := gadgetCopy_coord_eq_color (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(eval2 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (shiftedStep_tensor_ne_zero_imp (left_ne_zero_of_mul hx')).1)
    have hc p : IsPaddedEmbedding (eval2 (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine stacked_power_congr ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [shiftedStep_substitute_tensor hk hc, e']
      exact congrArg (· * _) (gadgetCopy_shiftedStep_tensor (x := fun v => x' (.inl v)) hs).symm
    · rw [shiftedStep_substitute_weight hk hc, upper_stack_mul, e']
      exact (congrArg (· + _) (gadgetCopy_shiftedStep_weight a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := gadgetCopy_coord_eq_color (left_ne_zero_of_mul h₁)
    have s₂ := gadgetCopy_coord_eq_color (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have hGenericFiberEq : eval2 (x₁ (.inl (.inr p))) p.1 = eval2 (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (stacked_power_congr hGenericFiberEq hc₁).values_unique hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_compatible_values (hk p.1) (hpat p)
    let x' : ∀ v, ((component2 (gadgetCopyConfig a v₀ c Y) (.inl v₀) c n k).mul (stack fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := shiftedStep_substitute_tensor hk hξ ▸ hx
      exact (congrArg (· * _) (gadgetCopy_shiftedStep_tensor (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem pow_T_ne_zero {b : WeightedTensor} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [scale2, prod_const]; exact pow_ne_zero _ hx⟩

private theorem T_ne_zero_of_mul_left {b b' : WeightedTensor} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem stack_pow_tensor_ne_zero : (stack fun m => pow (Y m) (k m)).T ≠ 0 :=
  stack_tensor_ne_zero fun m => pow_T_ne_zero (hY m) _

theorem value_stack_pow : (stack fun m => pow (Y m) (k m)).eval3 F = ∑ m, k m * (Y m).eval3 F :=
  (value_stack_eq_sum F _ fun m => pow_T_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => value_pow_eq_mul F (hY m) _)

include ha

theorem substitute_tensor_ne_zero : (a.attachFamily v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (single_eq (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem addWeight_value_le_substitute : (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F).eval3 F ≤ (a.attachFamily v₀ c Y).eval3 F := by
  refine value_le_of_shifted_bounds F (a := a.addWeightAt v₀ fun x => (Y (c x)).eval3 F) ha v₀ c fun n k h => ?_
  replace h : (component2 a v₀ c n k).T ≠ 0 := h
  have hm := StackedPowers.mul_tensor_ne_zero h (stack_pow_tensor_ne_zero k hY)
  have hs := mul_stack_step_substitute a v₀ c Y n k
  refine (shiftedStep_value_addWeight F a v₀ c (fun m => (Y m).eval3 F) h).trans_le ?_
  rw [← value_stack_pow F k hY, ← value_mul F h (stack_pow_tensor_ne_zero k hY)]
  exact (ForwardStep.value_le F hs hm).trans
    (shiftedStep_value_le F (a.attachFamily v₀ c Y) (.inl v₀) c (substitute_tensor_ne_zero v₀ c ha hY) (ForwardStep.ne_zero_of_ne_zero hs hm))

theorem substitute_value_le_gadgetCopy :
    (a.attachFamily v₀ c Y).eval3 F ≤ ((gadgetCopyConfig a v₀ c Y).addWeightAt (.inl v₀) fun x => (Y (c x)).eval3 F).eval3 F := by
  refine value_le_of_shifted_bounds F (substitute_tensor_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := substitute_step_gadgetCopy_mul a v₀ c Y n k
  have hl := T_ne_zero_of_mul_left (ForwardStep.ne_zero_of_ne_zero hs h)
  refine (ForwardStep.value_le F hs h).trans ?_
  rw [value_mul F hl (stack_pow_tensor_ne_zero k hY), value_stack_pow F k hY, ← shiftedStep_value_addWeight F (gadgetCopyConfig a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).eval3 F) hl]
  have ht : (gadgetCopyConfig a v₀ c Y).T ≠ 0 := by classical exact ForwardStep.ne_zero_of_ne_zero (step_to_copyExtension a v₀ c _) ha
  exact shiftedStep_value_le F ((gadgetCopyConfig a v₀ c Y).addWeightAt (.inl v₀) fun x => (Y (c x)).eval3 F) (.inl v₀) c ht hl

omit ha hY in
theorem copy_addWeight_comm_step {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.diagonalColorTensor v₀ c q).addWeightAt (.inl v₀) g).ForwardStep ((a.addWeightAt v₀ g).diagonalColorTensor v₀ c q) :=
  ForwardStep.of_predicate_reindex id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((weight_addVertexWeight (a.diagonalColorTensor v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (upper_stack_attach_copies a v₀ c
        q z)).trans
      ((weight_addVertexWeight a v₀ g _).symm.trans (upper_stack_attach_copies (a.addWeightAt v₀ g) v₀ c q z).symm))).le

end AuxiliaryTheory.PlanarValuation.StackedPowers
