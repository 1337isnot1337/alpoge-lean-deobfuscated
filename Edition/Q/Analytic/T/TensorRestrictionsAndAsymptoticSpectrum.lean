/- Reading edition
Develops a restriction preorder on tensor-like functions with products, Boolean indicators
and monotone subadditive functionals. Then extracts normalized multiplicative functionals
that satisfy prescribed linear inequalities using a compact cone argument.
-/

module
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Q.Analytic.C.CompactConeOfFunctionalsAndMultiplicativity

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma TensorRestricts.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : TensorRestricts S T) (h' : TensorRestricts T R) : TensorRestricts S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma TensorRestricts.sub2 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : TensorRestricts S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma TensorRestricts.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : TensorRestricts S T := by
  exact TensorRestricts.sub2 (fun _ _ => 1) g fun x => by simp [h]

lemma TensorRestricts.refl2 (S : (V → X) → K) : TensorRestricts S S := by
  exact TensorRestricts.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma TensorRestricts.compare_of_coordinate_dependence {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : TensorRestricts S T := by
  exact TensorRestricts.sub2 (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def tensor2 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma TensorRestricts.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : TensorRestricts S T) (h' : TensorRestricts S' T') : TensorRestricts (tensor2 S S') (tensor2 T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [tensor2, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [tensor2, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def controlledTensor (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma TensorRestricts.linear_combination2 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    TensorRestricts (fun z : V → Y => ∑ t, a (z o) t * G t z) (controlledTensor o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra hNonzero
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have hWitness := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hNonzero) v (Finset.mem_univ v)
    dsimp only at hWitness ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => hWitness (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [controlledTensor]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v hWitness
    simp [hWitness]

lemma TensorRestricts.of_linear_combination_eq (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : TensorRestricts S (controlledTensor o G) := by
  rw [funext h]
  exact TensorRestricts.linear_combination2 o a G

open Classical in
noncomputable def indicator2 (p : Prop) : K := if p then 1 else 0
lemma indicator_eq_one_eq_self (p : Prop) [Decidable p] : (indicator2 p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [indicator2, hp]
@[simp] lemma boolIndicator_true : (indicator2 True : K) = 1 := by
  simp [indicator2]
@[simp] lemma boolIndicator_false : (indicator2 False : K) = 0 := by
  simp [indicator2]
lemma indicator_mul (p q : Prop) : (indicator2 p * indicator2 q : K) = indicator2 (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator2, hp, hq]
lemma prod_boolIndicator (p : X → Prop) : (∏ i, indicator2 (p i) : K) = indicator2 (∀ i, p i) := by
  classical
  simp [indicator_eq_one_eq_self, Fintype.prod_boole]
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, indicator2 (a = i) * f i = f a := by
  classical
  simp [indicator_eq_one_eq_self]
@[simp] lemma sum_indicator_eq_mul_right (a : X) (f : X → K) : ∑ i, indicator2 (i = a) * f i = f a := by
  classical
  simp [indicator_eq_one_eq_self]

structure FiniteTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] FiniteTensor.fin
abbrev ofFunction (f : (V → X) → K) : FiniteTensor K V := ⟨X, f⟩
instance : Mul (FiniteTensor K V) := ⟨fun S T => ofFunction (tensor2 S.f T.f)⟩
instance : One (FiniteTensor K V) := ⟨ofFunction fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => TensorRestricts (FiniteTensor.f S) (FiniteTensor.f T)

private lemma mul_f (S T : FiniteTensor K V) : (S * T).f = tensor2 S.f T.f := rfl
private lemma one_f : (1 : FiniteTensor K V).f = fun _ => 1 := rfl

structure AsympRestriction (ψ : FiniteTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (ofFunction (F + G)) ≤ ψ (ofFunction F) + ψ (ofFunction G)
  zero : ∀ (X : Type) [Fintype X], ψ (ofFunction (0 : (V → X) → K)) = 0

variable {ψ φ : FiniteTensor K V → ℝ}

lemma AsympRestriction.upper_companion (h : AsympRestriction ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : TensorRestricts S T) :
    ψ (ofFunction S) ≤ ψ (ofFunction T) := by
  exact h.mono (ofFunction S) (ofFunction T) H
lemma AsympRestriction.sub2 (h : AsympRestriction ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (ofFunction S) ≤ ψ (ofFunction T) := by
  exact h.upper_companion (TensorRestricts.sub' g H)

lemma AsympRestriction.sum2 (h : AsympRestriction ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (ofFunction (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (ofFunction (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma AsympRestriction.val_sum_le_log_card (h : AsympRestriction ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (ofFunction (F i)) ≤ b) :
    ψ (ofFunction G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.sum2 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma AsympRestriction.nonneg2 (h : AsympRestriction ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (ofFunction (0 : (V → T.X) → K)) T
    (TensorRestricts.compare_of_coordinate_dependence default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma point_mass_restricts_of_ne_zero (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    TensorRestricts (fun x => if x = y then F y else 0) T := by
  classical
  exact TensorRestricts.sub2 (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma AsympRestriction.rowSchedule (h : AsympRestriction ψ) (T : FiniteTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.val_sum_le_log_card (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (point_mass_restricts_of_ne_zero T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma card_cone_asymp_restriction : Cone (fun T : FiniteTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | AsympRestriction ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.nonneg2 U, hf.rowSchedule U⟩⟩
  · have e : {ψ : FiniteTensor K V → ℝ | AsympRestriction ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (TensorRestricts.mul (TensorRestricts.refl2 S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (tensor2 S.f F) (tensor2 S.f G)).trans_eq'
        (congrArg (fun H => f (ofFunction H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (ofFunction H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact TensorRestricts.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [mul_f, tensor2]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (TensorRestricts.sub' (fun _ p => p.1) fun x => by simp [mul_f, tensor2, one_f]))
      (hf.mono _ _ (TensorRestricts.sub' (fun _ a => (a, ())) fun x => by simp [mul_f, tensor2, one_f]))

structure SubFamily (φ : FiniteTensor K V → ℝ) : Prop extends AsympRestriction φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem AsympRestriction.toFamily2 (h : AsympRestriction ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × FiniteTensor K V × ℝ × FiniteTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, SubFamily φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, hPhiMemCut⟩, hPhiOne, hm⟩ := (card_cone_asymp_restriction.cut2 R).convolveMatrix (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, hPhiOne, hm⟩, fun r hr => ?_⟩
  simpa [card_cone_asymp_restriction.one φ hφ] using hPhiMemCut r hr 1

lemma SubFamily.mul' (h : SubFamily φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (ofFunction (tensor2 S T)) = φ (ofFunction S) * φ (ofFunction T) := by
  exact h.mul (ofFunction S) (ofFunction T)

lemma SubFamily.one_le_height (h : SubFamily φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (ofFunction T) := by
  rw [← h.one]
  exact h.mono 1 (ofFunction T) (TensorRestricts.compare_of_coordinate_dependence (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma SubFamily.single_coordinate_le_one (h : SubFamily φ) (o : V) (a : X → K) : φ (ofFunction fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (TensorRestricts.compare_of_coordinate_dependence (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def scale2 (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma SubFamily.pow (h : SubFamily φ) (T : (V → X) → K) (n : ℕ) : φ (ofFunction (scale2 n T)) = φ (ofFunction T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (TensorRestricts.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [scale2])).trans h.one.le) (h.one_le_height _ (fun _ => Fin.elim0) (by simp [scale2]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (TensorRestricts.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [scale2, tensor2, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (TensorRestricts.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [scale2, tensor2, Fin.prod_univ_succ]))

end TensorRestrictions
