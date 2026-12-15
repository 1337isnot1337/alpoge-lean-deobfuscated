/- Reading edition
Extends equality tensor exponents to finite vertex sets and combines tensor sum and
coordinate movement estimates to derive a six-point distance inequality.
-/

module
public import Q.AdditionalResults.F.FalsePropositionIndicator
public import Mathlib.Data.Nat.Choose.Sum
public import Q.AdditionalResults.T.TensorFunctionalExtensionsByAveraging
public import Q.AdditionalResults.R.RealCastOfBinaryPowers
public import Q.AdditionalResults.B.BinaryWalshMatrixOrthogonality
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Q.AdditionalResults.T.TensorRestrictionCountsAndPowerBounds
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : FiniteTensor K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def modular_uniform_below_budget (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  indicator2 (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def equalityExponent (φ : FiniteTensor K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (ofFunction (modular_uniform_below_budget K Bool Q))) / Real.log 2

lemma SubFamily.all_eq_mono_card (h : SubFamily φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (ofFunction (modular_uniform_below_budget K X Q)) ≤ φ (ofFunction (modular_uniform_below_budget K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.upper_companion (RatRestricts.sub' (fun _ => e) fun x => by simp [modular_uniform_below_budget])

lemma SubFamily.all_eq_fun_pow (h : SubFamily φ) (n Q) :
    φ (ofFunction (modular_uniform_below_budget K (Fin n → X) Q)) = φ (ofFunction (modular_uniform_below_budget K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [modular_uniform_below_budget, scale2, prod_boolIndicator, funext_iff]; congr 1; grind

lemma SubFamily.one_le_all_eq (h : SubFamily φ) [Nonempty X] (Q) : 1 ≤ φ (ofFunction (modular_uniform_below_budget K X Q)) :=
  h.one_le_height _ (fun _ => Classical.arbitrary X) (by simp [modular_uniform_below_budget])

lemma SubFamily.equalityExponent_nonneg (h : SubFamily φ) (Q) : 0 ≤ equalityExponent φ Q :=
  div_nonneg (Real.log_nonneg (h.one_le_all_eq Q)) (Real.log_nonneg one_le_two)

lemma SubFamily.all_eq_bool_eq_two_rpow (h : SubFamily φ) (Q) : φ (ofFunction (modular_uniform_below_budget K Bool Q)) = 2 ^ equalityExponent φ Q := by
  rw [equalityExponent, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_all_eq Q))]

lemma SubFamily.all_eq_eq_card_rpow (h : SubFamily φ) [Nonempty X] (Q) :
    φ (ofFunction (modular_uniform_below_budget K X Q)) = (Fintype.card X : ℝ) ^ equalityExponent φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.equalityExponent_nonneg Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ equalityExponent φ Q) ^ n = (a ^ n) ^ equalityExponent φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow_le_poly_mul_pow (C := 2 ^ equalityExponent φ Q) 0 (by positivity) fun n => ?_)
    (le_of_pow_le_poly_mul_pow (C := 2 ^ equalityExponent φ Q) 0 (one_pos.trans_le (h.one_le_all_eq Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.all_eq_fun_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.all_eq_mono_card (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.all_eq_fun_pow, h.all_eq_bool_eq_two_rpow, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.all_eq_mono_card (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.all_eq_fun_pow, h.all_eq_bool_eq_two_rpow, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma equalityExponent_triple (u v w : V) : equalityExponent φ {u, v, w} = g φ u v w := by
  unfold equalityExponent g; congr 4; ext x; simp only [modular_uniform_below_budget, wittVariables]; congr 1; simp; grind
lemma equalityExponent_pair (u v : V) : equalityExponent φ {u, v} = d φ u v := by rw [d, ← equalityExponent_triple]; simp
lemma all_eq_insert_of_mem (ha : a ∈ Q) (x : V → X) :
    modular_uniform_below_budget K X (insert c Q) x = indicator2 (x a = x c) * modular_uniform_below_budget K X Q x := by
  simp only [modular_uniform_below_budget, indicator_mul, mem_insert]; congr 1; grind
lemma SubFamily.equalityExponent_insert_le (h : SubFamily φ) (ha : a ∈ Q) (c) : equalityExponent φ (insert c Q) ≤ d φ a c + equalityExponent φ Q := by
  refine le_of_two_rpow_le_two_rpow ?_
  rw [← h.all_eq_bool_eq_two_rpow, funext (all_eq_insert_of_mem ha)]
  exact h.pointwise_mul_le_two_rpow _ _ (by simpa using h.equality_indicator_le_two_rpow (Y := Bool) (r := 1) (by simp) a c id id) (h.all_eq_bool_eq_two_rpow Q).le

omit [Fintype X] in
lemma RatRestricts.sum_restricts_all_eq_tensor {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, RatRestricts (S t) T) :
    RatRestricts (∑ t, S t) (tensor2 (modular_uniform_below_budget K ι univ) T) :=
  RatRestricts.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [tensor2, modular_uniform_below_budget] using h t)
    fun z hz v => FiniteConstructions.of_indicator_ne_zero (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma SubFamily.pull (h : SubFamily φ) (σ : W → V) : ∃ ψ : FiniteTensor K W → ℝ, SubFamily ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : SubFamily fun S : FiniteTensor K W => φ (ofFunction (push σ S.f)) := ⟨⟨fun S T R => h.upper_companion (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.single_coordinate_le_one default fun _ => 1) (h.one_le_height _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.sub2 (S := push _ (tensor2 S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.sub2 (T := push _ (tensor2 S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (le_of_two_rpow_le_two_rpow ?_) (le_of_two_rpow_le_two_rpow ?_)⟩
  · rw [d, ← hψ.triple_eq_bool_eq_two_rpow]
    have := h.equality_indicator_le_two_rpow (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.sub2 (fun _ s => s) fun x => by simp [push, wittVariables]) this
  · rw [d, d, ← h.triple_eq_bool_eq_two_rpow, ← hψ.triple_eq_bool_eq_two_rpow]; exact h.sub2 (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma exists_equiv_mem_iff_is_left {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma prod_add_eq_sum_by_card (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma prod_ite_eq_prod_mul_prod {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma nonempty_sub_of_le {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma SubFamily.add_le_two_rpow_equalityExponent (h : SubFamily φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (ofFunction F) ≤ 2 ^ A) (hG : φ (ofFunction G) ≤ 2 ^ A) :
    φ (ofFunction (F + G)) ≤ 2 ^ (equalityExponent φ univ + A) := by
  refine le_of_pow_le_poly_mul_pow (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.val_sum_le_log_card (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [scale2, prod_add_eq_sum_by_card])
    (b := (2 ^ (equalityExponent φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := exists_equiv_mem_iff_is_left e
  have := nonempty_sub_of_le (Nat.le_of_lt_succ j.2)
  refine (h.upper_companion (RatRestricts.sum_restricts_all_eq_tensor (T := tensor2 (scale2 j F) (scale2 l G)) fun B => RatRestricts.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    prod_ite_eq_prod_mul_prod (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.all_eq_eq_card_rpow, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.nonneg2 (ofFunction F); have := h.nonneg2 (ofFunction G); have := h.equalityExponent_nonneg univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def fourCoordinateTensor {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma SubFamily.move_first_fourCoordinateTensor {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : SubFamily φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (ofFunction (fourCoordinateTensor a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (ofFunction (fourCoordinateTensor b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.upper_companion (RatRestricts.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma SubFamily.eval_low_rank_bound (h : SubFamily φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (ofFunction (fourCoordinateTensor a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.move_first_fourCoordinateTensor hl a b c e b _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hm _ _ _ _ q _).trans ?_; gcongr
  exact h.exists_basis_rank_le_card_sq hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem exists_uniform_weighted_dist_bound (m v : ℕ) (hWitness : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : FiniteTensor K V → ℝ), SubFamily φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' hWitness]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l :=
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, cast_two_pow_eq_real_rpow]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← cast_two_pow_eq_real_rpow]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← cast_two_pow_eq_real_rpow, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.eval_low_rank_bound hl.le hY.le r1 0 1 2 3 4 (fun s t => indicator2 (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => indicator2 (t = s.2 ::ₛ s.1)
  have t2 := h.eval_low_rank_bound hl.le hY.le r2 0 3 2 1 5 (fun s t => indicator2 (s.1 = s.2 ::ₛ t))
    fun s t => indicator2 (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have hSymSumAux := (h.sub2 (S := fourCoordinateTensor 0 1 2 3 fun x y z w => ∑ t : Sym Y i, indicator2 (x = w ::ₛ t) *
    (indicator2 (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.two_rpow_le_triple_eq hl.ge 0 2 2) (h.two_rpow_le_triple_eq hY.ge 1 3 3) (by positivity) (h.nonneg2 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := le_of_two_rpow_le_two_rpow (lo.trans (le_trans (h.sub2 (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.add_le_two_rpow_equalityExponent _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (hSymSumAux.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.equalityExponent_insert_le (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.equalityExponent_insert_le (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have hFinsetAux := h.equalityExponent_insert_le (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have hFiveAtZero := h.equalityExponent_insert_le (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [equalityExponent_pair] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at hFiveAtZero
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.d_self] at this
    simp only [eq, Matrix.cons_val, d_comm c, d_comm e b'] at this g1 g2 hFinsetAux hFiveAtZero
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [tensor2, wittVariables, fourCoordinateTensor, Pi.add_apply, and_self, mul_assoc, sum_indicator_eq_mul]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, indicator2 (A = w ::ₛ t) * (indicator2 (C = y ::ₛ t) * -(C.1.count y : K)) =
        indicator2 (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (indicator2 (A = _)), sum_indicator_eq_mul, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [indicator_mul, boolIndicator_of_false q, boolIndicator_of_false fun e => q (by rw [e.1, e.2])]; simp

end TensorRestrictions
