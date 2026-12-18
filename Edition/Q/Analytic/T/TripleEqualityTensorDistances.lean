/- Reading edition
Defines logarithmic exponents for triple equality tensors, derives their cardinality
scaling, and proves that the induced pairwise distance is a pseudometric bounded by one.
-/

module
public import Q.Analytic.T.TensorRestrictionsAndAsymptoticSpectrum
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace TensorRestrictions
open Finset Filter
set_option linter.unusedSectionVars false

lemma le_of_pow_le_poly_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : FiniteTensor K V → ℝ}

noncomputable def wittVariables (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  indicator2 (x u = x v ∧ x u = x w)

noncomputable def g (φ : FiniteTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (ofFunction (wittVariables K Bool u v w))) / Real.log 2
noncomputable def d (φ : FiniteTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma SubFamily.triple_eq_mono_card (h : SubFamily φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (ofFunction (wittVariables K X u v w)) ≤ φ (ofFunction (wittVariables K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.sub2 (fun _ => f) fun x => by simp [wittVariables]

lemma SubFamily.triple_eq_fun_pow (h : SubFamily φ) (n u v w) :
    φ (ofFunction (wittVariables K (Fin n → X) u v w)) = φ (ofFunction (wittVariables K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [scale2, wittVariables, prod_boolIndicator, funext_iff, forall_and]

lemma SubFamily.one_le_triple_eq (h : SubFamily φ) [Nonempty X] (u v w) : 1 ≤ φ (ofFunction (wittVariables K X u v w)) :=
  h.one_le_height _ (fun _ => Classical.arbitrary X) (by simp [wittVariables])

lemma SubFamily.g_nonneg2 (h : SubFamily φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_triple_eq (X := Bool) u v w)) (by positivity)
lemma SubFamily.d_nonneg (h : SubFamily φ) (u v) : 0 ≤ d φ u v := h.g_nonneg2 u v v

lemma SubFamily.triple_eq_bool_eq_two_rpow (h : SubFamily φ) (u v w) : φ (ofFunction (wittVariables K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.one_le_triple_eq (X := Bool) u v w])).symm

private lemma le_of_pow_comparison_via_two {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  le_of_pow_le_poly_mul_pow 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma SubFamily.triple_eq_eq_card_rpow (h : SubFamily φ) [Nonempty X] (u v w) :
    φ (ofFunction (wittVariables K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.triple_eq_mono_card hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.g_nonneg2 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.triple_eq_fun_pow, h.triple_eq_bool_eq_two_rpow, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (le_of_pow_comparison_via_two Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (le_of_pow_comparison_via_two Fintype.card_ne_zero (zero_lt_one.trans_le (h.one_le_triple_eq u v w)) (by positivity)
      q.2 p.1)

lemma SubFamily.triple_eq_le_two_rpow (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (ofFunction (wittVariables K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show wittVariables K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.triple_eq_eq_card_rpow, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg2 u v w)

lemma SubFamily.two_rpow_le_triple_eq (h : SubFamily φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (ofFunction (wittVariables K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.triple_eq_eq_card_rpow, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg2 u v w)

lemma le_of_two_rpow_le_two_rpow {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma TensorRestricts.move (u v : V) (G : X → (V → Y) → K) : TensorRestricts (controlledTensor u G) (tensor2 (wittVariables K X u v v) (controlledTensor v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact TensorRestricts.sub' (fun _ p => (p.1, p)) fun z => by simp [tensor2, controlledTensor, wittVariables]
  · exact (TensorRestricts.of_linear_combination_eq v (fun _ _ => 1) (G := fun t z => indicator2 ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [controlledTensor]).trans
      (TensorRestricts.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [controlledTensor, tensor2, wittVariables, Ne.symm huv])

lemma SubFamily.move (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (ofFunction (controlledTensor u G)) ≤ 2 ^ (r * d φ u v) * φ (ofFunction (controlledTensor v G)) :=
  (h.upper_companion (TensorRestricts.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.triple_eq_le_two_rpow hr u v v) (h.nonneg2 _)

lemma d_comm (u v) : d φ u v = d φ v u := by
  unfold d g wittVariables
  simp only [and_self, eq_comm]

lemma SubFamily.d_self (h : SubFamily φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.sub2 (fun _ => @id Bool) fun x => by simp [wittVariables]).trans
    (h.single_coordinate_le_one u fun _ : Bool => (1:K))) (h.one_le_triple_eq (X := Bool) u u u)]

lemma SubFamily.d_le_one (h : SubFamily φ) (u v) : d φ u v ≤ 1 := by
  have := h.val_sum_le_log_card (G := wittVariables K Bool u v v)
    (fun b x => indicator2 (x u = b) * indicator2 (x v = b))
    (fun x => by simp only [wittVariables, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.upper_companion (TensorRestricts.compare_of_coordinate_dependence u (fun t => indicator2 (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.single_coordinate_le_one v fun t : Bool => indicator2 (t = b))
  exact le_of_two_rpow_le_two_rpow ((h.triple_eq_bool_eq_two_rpow u v v).symm.trans_le (by simpa using this))

lemma SubFamily.degree_blockSum_ge (h : SubFamily φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := indicator2 (s = z w)
  have h2 : φ (ofFunction (controlledTensor v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.d_self, Real.rpow_zero]; exact h.single_coordinate_le_one v fun p : Bool × Bool => indicator2 (p.1 = p.2)
    · exact (h.sub2 (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [wittVariables, controlledTensor, G, Ne.symm hvw]).trans (h.triple_eq_bool_eq_two_rpow v w w).le
  refine le_of_two_rpow_le_two_rpow ((h.triple_eq_bool_eq_two_rpow u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.sub2 (fun _ b => (b, b)) fun x => by simp [wittVariables, controlledTensor, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma SubFamily.exists_basis_rank_le_card_sq (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (ofFunction fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.upper_companion (TensorRestricts.linear_combination2 p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.single_coordinate_le_one q fun pr : X × Y => b pr.2 pr.1)))

end TensorRestrictions
