/- Reading edition
Proves closure of tensor restrictions and builds the cone of monotone subadditive
functionals with ψ 0 = 0. Given ψ 1 = 1 and inequalities preserved after tensoring
with any U, extracts a normalized multiplicative φ and proves φ(T^⊗n) = φ(T)^n.
-/

module
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Q.AdditionalResults.M.MultiplicativeFunctionalsOnCones

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma TensorRestricts.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : TensorRestricts S T) (h' : TensorRestricts T R) : TensorRestricts S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma TensorRestricts.sub2 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : TensorRestricts S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [hWitness]), zero_mul]

omit [Fintype X] in
lemma TensorRestricts.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : TensorRestricts S T :=
  TensorRestricts.sub2 (fun _ _ => 1) g (by simpa using h)

lemma TensorRestricts.refl2 (S : (V → X) → K) : TensorRestricts S S := TensorRestricts.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma TensorRestricts.of_single_coord_mul {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : TensorRestricts S T :=
  TensorRestricts.sub2 (fun v x => if v = o then a x else 1) g (by simpa using h)

def tensor2 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma TensorRestricts.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : TensorRestricts S T) (h' : TensorRestricts S' T') : TensorRestricts (tensor2 S S') (tensor2 T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [tensor2, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def controlledTensor (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma TensorRestricts.linear_combination2 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    TensorRestricts (fun z : V → Y => ∑ t, a (z o) t * G t z) (controlledTensor o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra hNonzero
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul hNonzero) v (mem_univ v)
    by_cases hWitness : v = o
    · subst hWitness; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ hWitness => by simp [hWitness]) (by simp)]
    simp [controlledTensor]

lemma TensorRestricts.of_linear_combination_eq (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : TensorRestricts S (controlledTensor o G) := by
  rw [funext h]; exact TensorRestricts.linear_combination2 o a G

open Classical in
noncomputable def indicator2 (p : Prop) : K := if p then 1 else 0
lemma indicator2_eq_ite (p : Prop) [Decidable p] : (indicator2 p : K) = if p then 1 else 0 := by
  unfold indicator2; congr
@[simp] lemma boolIndicator_true : (indicator2 True : K) = 1 := by simp [indicator2]
@[simp] lemma boolIndicator_false : (indicator2 False : K) = 0 := by simp [indicator2]
lemma indicator_mul (p q : Prop) : (indicator2 p * indicator2 q : K) = indicator2 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_boolIndicator (p : X → Prop) : (∏ i, indicator2 (p i) : K) = indicator2 (∀ i, p i) := by
  classical
  simp only [indicator2_eq_ite, prod_boole]; congr 1; simp
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, indicator2 (a = i) * f i = f a := by
  classical simp [indicator2_eq_ite]
@[simp] lemma sum_indicator_eq_mul_right (a : X) (f : X → K) : ∑ i, indicator2 (i = a) * f i = f a := by
  classical simp [indicator2_eq_ite]

structure FiniteTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] FiniteTensor.fin
abbrev ofFunction (f : (V → X) → K) : FiniteTensor K V := ⟨X, f⟩
instance : Mul (FiniteTensor K V) := ⟨fun S T => ofFunction (tensor2 S.f T.f)⟩
instance : One (FiniteTensor K V) := ⟨ofFunction fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => TensorRestricts (FiniteTensor.f S) (FiniteTensor.f T)

structure SubaddFunctional (ψ : FiniteTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (ofFunction (F + G)) ≤ ψ (ofFunction F) + ψ (ofFunction G)
  zero : ∀ (X : Type) [Fintype X], ψ (ofFunction (0 : (V → X) → K)) = 0

variable {ψ φ : FiniteTensor K V → ℝ}

lemma SubaddFunctional.mono_ofFunction (h : SubaddFunctional ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : TensorRestricts S T) :
    ψ (ofFunction S) ≤ ψ (ofFunction T) := h.mono _ _ H
lemma SubaddFunctional.mono_of_subst (h : SubaddFunctional ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (ofFunction S) ≤ ψ (ofFunction T) := h.mono_ofFunction (TensorRestricts.sub' g H)

lemma SubaddFunctional.sum2 (h : SubaddFunctional ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (ofFunction (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (ofFunction (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma SubaddFunctional.sum_le_card_mul (h : SubaddFunctional ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (ofFunction (F i)) ≤ b) :
    ψ (ofFunction G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.sum2 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma SubaddFunctional.nonneg2 (h : SubaddFunctional ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (TensorRestricts.of_single_coord_mul default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma point_mass_restricts_of_ne_zero (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    TensorRestricts (fun x => if x = y then F y else 0) T := by
  refine TensorRestricts.sub2 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma SubaddFunctional.le_card_mul_one (h : SubaddFunctional ψ) (T : FiniteTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.sum_le_card_mul (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert point_mass_restricts_of_ne_zero T.f y (1 : FiniteTensor K V).f (fun _ => ()) one_ne_zero

lemma subaddFunctional_cone : Cone (fun T : FiniteTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | SubaddFunctional ψ} where
  closed := by
    have : {ψ : FiniteTensor K V → ℝ | SubaddFunctional ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : FiniteTensor K V) (G), {ψ | ψ (ofFunction (S.f + G)) ≤ ψ S + ψ (ofFunction G)}) ∩
        ⋂ (S : FiniteTensor K V), {ψ | ψ (ofFunction (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (ofFunction F) G, fun X _ => h.2 (ofFunction (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((TensorRestricts.refl2 _).mul h),
    fun X _ F G => by
      have : tensor2 S.f (F + G) = tensor2 S.f F + tensor2 S.f G := funext fun z => by simp [tensor2, mul_add]
      show f (ofFunction (tensor2 S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : tensor2 S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [tensor2]
      show f (ofFunction (tensor2 S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (TensorRestricts.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (TensorRestricts.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (TensorRestricts.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  bounds f hf U := ⟨hf.nonneg2 U, hf.le_card_mul_one U⟩

structure NormMultFunctional (φ : FiniteTensor K V → ℝ) : Prop extends SubaddFunctional φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem SubaddFunctional.exists_normMultFunctional (h : SubaddFunctional ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × FiniteTensor K V × ℝ × FiniteTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, NormMultFunctional φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, hGProperty⟩ := (subaddFunctional_cone.cut2 R).exists_multiplicative (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, hGProperty⟩, fun r hr => by simpa [hGProperty, g1] using hg.2 r hr 1⟩

lemma NormMultFunctional.mul' (h : NormMultFunctional φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (ofFunction (tensor2 S T)) = φ (ofFunction S) * φ (ofFunction T) := h.mul (ofFunction S) (ofFunction T)

lemma NormMultFunctional.one_le_of_ne_zero (h : NormMultFunctional φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (ofFunction T) := by
  rw [← h.one]
  exact h.mono _ _ (TensorRestricts.of_single_coord_mul default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma NormMultFunctional.single_coordinate_le_one (h : NormMultFunctional φ) (o : V) (a : X → K) : φ (ofFunction fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (TensorRestricts.of_single_coord_mul o a (fun _ _ => ()) fun x => (mul_one _).symm)

def tensorPow (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma NormMultFunctional.pow (h : NormMultFunctional φ) (T : (V → X) → K) (n : ℕ) : φ (ofFunction (tensorPow n T)) = φ (ofFunction T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.single_coordinate_le_one default fun _ => 1) (h.one_le_of_ne_zero _ default (by simp [tensorPow]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (TensorRestricts.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (TensorRestricts.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [tensorPow, tensor2, Fin.prod_univ_succ, Fin.tail]

end TensorRestrictions
