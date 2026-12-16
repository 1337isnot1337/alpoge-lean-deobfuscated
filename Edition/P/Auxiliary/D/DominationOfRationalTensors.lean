/- Reading edition
Develops IntRestricts, RatRestricts and mutual integral Equivalent on rational
tensors across tensor products, powers, pushforwards, sums and diagonals. Proves
denominator clearing, Integral closure, push_update and supportLogLe restriction.
-/

module

public import P.Auxiliary.S.SigmaTensorComponentDecomposition
public import P.Auxiliary.C.ControlledTensorControlTransfer
import P.Auxiliary.T.TensorRestrictionsOverSubrings

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem IntRestricts.toRatRestricts {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IntRestricts S T) : RatRestricts S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem IntRestricts.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IntRestricts S T)
    (h' : IntRestricts T U) : IntRestricts S U :=
  int_restriction_iff_restrictsOver_bot.2 ((int_restriction_iff_restrictsOver_bot.1 h).trans (int_restriction_iff_restrictsOver_bot.1 h'))

protected theorem IntRestricts.sub2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : IntRestricts S T :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.sub2 _ (fun _ _ => intCast_mem _ _) g h)

theorem IntRestricts.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : IntRestricts S T :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.sub' g h)

theorem IntRestricts.extend2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : IntRestricts S T :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.extend2 e he h h0)

protected theorem IntRestricts.refl2 (S : (∀ v, X v) → ℚ) : IntRestricts S S := IntRestricts.sub' (fun _ x => x) fun _ => rfl

protected theorem IntRestricts.tensor2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : IntRestricts S T) (h' : IntRestricts S' T') :
    IntRestricts (tensor2 S S') (tensor2 T T') :=
  int_restriction_iff_restrictsOver_bot.2 ((int_restriction_iff_restrictsOver_bot.1 h).tensor2 (int_restriction_iff_restrictsOver_bot.1 h'))

protected theorem IntRestricts.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, IntRestricts (S i) (T i)) :
    IntRestricts (bigTensor S) (bigTensor T) :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.bigTensor fun i => int_restriction_iff_restrictsOver_bot.1 (h i))

protected theorem IntRestricts.tensorPow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IntRestricts S T) (n : ℕ) : IntRestricts (tensorPow n S) (tensorPow n T) :=
  IntRestricts.bigTensor (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem IntRestricts.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IntRestricts S T)
    (f : V → V') : IntRestricts (push f S) (push f T) :=
  int_restriction_iff_restrictsOver_bot.2 ((int_restriction_iff_restrictsOver_bot.1 h).push f)

theorem IntRestricts.preserves_integral {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IntRestricts S T) (hT : Integral T) :
    Integral S :=
  integral_iff_mem_bot.2 ((int_restriction_iff_restrictsOver_bot.1 h).mem_of_mem (integral_iff_mem_bot.1 hT))

protected theorem IntRestricts.sum2 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, IntRestricts (S i) T) :
    IntRestricts (∑ i, S i) (AuxiliaryTheory.tensor2 (diagonalIndicator (A := ι) univ) T) :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.sum2 fun i => int_restriction_iff_restrictsOver_bot.1 (h i))

theorem IntRestricts.linear_combination2 {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    IntRestricts (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (controlledTensor u G) :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.linear_combination2 u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem exists_clear_denominators2 {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem RatRestricts.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : RatRestricts S T)
    (h' : RatRestricts T U) : RatRestricts S U :=
  restriction_iff_restrictsOver_top.2 ((restriction_iff_restrictsOver_top.1 h).trans (restriction_iff_restrictsOver_top.1 h'))

protected theorem RatRestricts.sub2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : RatRestricts S T :=
  restriction_iff_restrictsOver_top.2 (RestrictsOver.sub2 a (fun _ _ => Subring.mem_top _) g h)

theorem RatRestricts.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : RatRestricts S T := (IntRestricts.sub' g h).toRatRestricts

protected theorem RatRestricts.refl2 (S : (∀ v, X v) → ℚ) : RatRestricts S S := (IntRestricts.refl2 S).toRatRestricts

protected theorem RatRestricts.tensor2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : RatRestricts S T) (h' : RatRestricts S' T') : RatRestricts (tensor2 S S') (tensor2 T T') :=
  restriction_iff_restrictsOver_top.2 ((restriction_iff_restrictsOver_top.1 h).tensor2 (restriction_iff_restrictsOver_top.1 h'))

protected theorem RatRestricts.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, RatRestricts (S i) (T i)) :
    RatRestricts (bigTensor S) (bigTensor T) :=
  restriction_iff_restrictsOver_top.2 (RestrictsOver.bigTensor fun i => restriction_iff_restrictsOver_top.1 (h i))

protected theorem RatRestricts.tensorPow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S T) (n : ℕ) : RatRestricts (tensorPow n S) (tensorPow n T) :=
  RatRestricts.bigTensor (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem RatRestricts.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S T)
    (f : V → V') : RatRestricts (push f S) (push f T) :=
  restriction_iff_restrictsOver_top.2 ((restriction_iff_restrictsOver_top.1 h).push f)

protected theorem RatRestricts.sum2 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, RatRestricts (S i) T) :
    RatRestricts (∑ i, S i) (AuxiliaryTheory.tensor2 (diagonalIndicator (A := ι) univ) T) :=
  restriction_iff_restrictsOver_top.2 (RestrictsOver.sum2 fun i => restriction_iff_restrictsOver_top.1 (h i))

theorem RatRestricts.linear_combination2 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    RatRestricts (fun z => ∑ t, a (z u) t * G t z) (controlledTensor u G) :=
  restriction_iff_restrictsOver_top.2 (RestrictsOver.linear_combination2 u a (fun _ _ => Subring.mem_top _) G)

protected theorem RatRestricts.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : RatRestricts (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact RatRestricts.sub2 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem RatRestricts.ne_zero_of_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (localApply_zero A))

theorem RatRestricts.prod_coeff_dominated [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    RatRestricts (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : RatRestricts (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    RatRestricts.sub2 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (RatRestricts.smul _ T)

protected theorem RatRestricts.restricts_diagonal_of_support_subset_range [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : RatRestricts T (diagonalIndicator (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, RatRestricts (S a) one := fun a =>
    (RatRestricts.smul _ _).trans (RatRestricts.prod_coeff_dominated (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have hSFormula : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right hWitness.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => hSFormula a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (RatRestricts.sum2 hS).trans (RatRestricts.sub' (fun _ z => z.1) fun z => mul_one _)

theorem RatRestricts.exists_scaled_integral {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S T) :
    ∃ q : ℕ, 0 < q ∧ IntRestricts ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, hDataZ⟩ := exists_clear_denominators2 fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, int_restriction_iff_restrictsOver_bot.2 ⟨fun v x y => q * A v x y, fun v x y => hDataZ ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, localApply, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem diagonal_eq_one {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : diagonalIndicator S z = 1 :=
  ite_eq_left h

private theorem diagonal_eq_zero2 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : diagonalIndicator S z = 0 :=
  ite_eq_right h

theorem tensor_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensor2 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem bigTensor_ne_zero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    bigTensor T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem tensorPow_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : tensorPow n T ≠ 0 :=
  bigTensor_ne_zero (X := fun _ : Fin n => X) fun _ => hT

theorem push_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem diagonal_ne_zero {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : diagonalIndicator (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [diagonalIndicator]⟩

protected theorem Integral.tensor2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (tensor2 S T) :=
  integral_iff_mem_bot.2 fun _ => mul_mem (integral_iff_mem_bot.1 hS _) (integral_iff_mem_bot.1 hT _)

protected theorem Integral.bigTensor {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (bigTensor T) :=
  integral_iff_mem_bot.2 fun _ => prod_mem fun i _ => integral_iff_mem_bot.1 (h i) _

protected theorem Integral.tensorPow {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (tensorPow n T) :=
  Integral.bigTensor (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem integral_diagonal {A : Type} [DecidableEq A] (S : Finset V) : Integral (diagonalIndicator (A := A) S) := by
  refine integral_iff_mem_bot.2 fun z => ?_
  unfold diagonalIndicator
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem exists_integral_scaling (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, hDataZ⟩ := exists_clear_denominators2 T
  ⟨q, hq, integral_iff_mem_bot.2 hDataZ⟩

def Equivalent (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := IntRestricts S T ∧ IntRestricts T S

theorem Equivalent.of_equiv3 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : Equivalent S T :=
  ⟨IntRestricts.sub' (fun v => e v) h, IntRestricts.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem tensor_comm (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Equivalent (tensor2 S T) (tensor2 T S) :=
  Equivalent.of_equiv3 (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem tensor_assoc2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    Equivalent (tensor2 (tensor2 S T) U) (tensor2 S (tensor2 T U)) :=
  Equivalent.of_equiv3 (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem tensorPow_add (T : (∀ v, X v) → ℚ) (m n : ℕ) : Equivalent (tensorPow (m + n) T) (tensor2 (tensorPow m T) (tensorPow n T)) :=
  Equivalent.of_equiv3 (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem tensorPow_mul (T : (∀ v, X v) → ℚ) (m n : ℕ) : Equivalent (tensorPow (m * n) T) (tensorPow m (tensorPow n T)) := by
  refine Equivalent.of_equiv3
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [tensorPow, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem tensorPow_one (T : (∀ v, X v) → ℚ) : Equivalent (tensorPow 1 T) T :=
  Equivalent.of_equiv3 (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem tensorPow_tensor (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    Equivalent (tensorPow n (tensor2 S T)) (tensor2 (tensorPow n S) (tensorPow n T)) :=
  Equivalent.of_equiv3 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem diagonal_le_of_card_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : IntRestricts (diagonalIndicator (A := A) S) (diagonalIndicator (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine IntRestricts.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [diagonal_eq_one hz, diagonal_eq_one fun u hu v hWitness => congrArg e (hz u hu v hWitness)]
  · rw [diagonal_eq_zero2 hz, diagonal_eq_zero2 fun h => hz fun u hu v hWitness => e.injective (h u hu v hWitness)]

theorem tensor_diagonal {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    Equivalent (tensor2 (diagonalIndicator (A := A) S) (diagonalIndicator (A := B) S)) (diagonalIndicator (A := A × B) S) :=
  Equivalent.of_equiv3 (fun _ => Equiv.refl _) fun z => by
    simp only [tensor2, diagonalIndicator, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem tensorPow_diagonal {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    Equivalent (tensorPow n (diagonalIndicator (A := A) S)) (diagonalIndicator (A := Fin n → A) S) := by
  refine Equivalent.of_equiv3 (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, diagonalIndicator S (fun v => z v i) = diagonalIndicator S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [diagonal_eq_one hz]
    exact prod_eq_one fun i _ => diagonal_eq_one fun u hu v hWitness => congrFun (hz u hu v hWitness) i
  · rw [diagonal_eq_zero2 hz]
    by_contra hNonzero
    refine hz fun u hu v hWitness => funext fun i => ?_
    by_contra hi
    exact hNonzero (prod_eq_zero (mem_univ i) (diagonal_eq_zero2 fun h => hi (h u hu v hWitness)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem IntRestricts.le_sigma_component [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : IntRestricts (T i) (sigmaTensor T) :=
  IntRestricts.sub' (fun _ x => ⟨i, x⟩) fun x => (sigmaTensor_mk T i x).symm

theorem IntRestricts.sum_le_sigma {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, IntRestricts (S i) (T i)) :
    IntRestricts (∑ i, S i) (AuxiliaryTheory.sigmaTensor T) :=
  int_restriction_iff_restrictsOver_bot.2 (RestrictsOver.sum_le_sigma fun i => int_restriction_iff_restrictsOver_bot.1 (h i))

theorem RatRestricts.sum_le_sigma {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, RatRestricts (S i) (T i)) :
    RatRestricts (∑ i, S i) (AuxiliaryTheory.sigmaTensor T) :=
  restriction_iff_restrictsOver_top.2 (RestrictsOver.sum_le_sigma fun i => restriction_iff_restrictsOver_top.1 (h i))

protected theorem Integral.sigmaTensor {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (sigmaTensor T) := by
  refine integral_iff_mem_bot.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integral_iff_mem_bot.1 (h i) _, zero_mem _]

theorem sigma_eq_sum (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, sigmaTensor T = ∑ i, S i ∧ ∀ i, IntRestricts (S i) (T i) :=
  ⟨sigmaComponent T, sigmaTensor_eq_sum_components T, fun i => IntRestricts.extend2 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (sigmaComponent_mk T i) fun _ => mem_range_of_sigmaComponent_ne_zero⟩
end

def edgeDiagonal {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem IntRestricts.move_diagonal {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    IntRestricts (controlledTensor q G) (AuxiliaryTheory.tensor2 (controlledTensor u G) (diagonalIndicator (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact IntRestricts.sub' (fun _ x => (x, x.2)) fun z => by simp [tensor2, diagonalIndicator]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := controlledTensor_move_control (X := X) u q h a₀
  exact int_restriction_iff_restrictsOver_bot.2 ⟨_, fun _ _ _ => ite_mem_subring (one_mem _) (zero_mem _), hB G⟩

theorem IntRestricts.push_update [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    IntRestricts (AuxiliaryTheory.push (Function.update f v q) T)
      (AuxiliaryTheory.tensor2 (AuxiliaryTheory.push f T) (diagonalIndicator (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have hPushUpdate : IntRestricts (AuxiliaryTheory.push (Function.update f v q) T) (controlledTensor q G) := by
    have hsum : AuxiliaryTheory.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : AuxiliaryTheory.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have hImageNe : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [hImageNe, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact IntRestricts.linear_combination2 (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have hIntRestricts : IntRestricts (controlledTensor (f v) G) (AuxiliaryTheory.push f T) := by
    refine IntRestricts.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact hPushUpdate.trans ((IntRestricts.move_diagonal (f v) q G).trans (hIntRestricts.tensor2 (IntRestricts.refl2 _)))

section
variable {P : Type}

theorem LabeledTensor.bound_self (x : LabeledTensor P) : x.supportLogLe x.logFormatSize :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem LabeledTensor.supportLogLe.nonneg2 {x : LabeledTensor P} {N : ℝ} (h : x.supportLogLe N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem LabeledTensor.supportLogLe.mono {x : LabeledTensor P} {N N' : ℝ} (h : x.supportLogLe N) (hN : N ≤ N') : x.supportLogLe N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem LabeledTensor.supportLogLe.exists_restriction {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (mkLabeled T y).supportLogLe N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      Equivalent T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, IntRestricts.extend2 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    IntRestricts.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end AuxiliaryTheory
