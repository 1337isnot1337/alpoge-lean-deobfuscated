/- Reading edition
Defines computable complex functions via Gaussian rational approximations with error 2⁻ⁿ
and proves closure under arithmetic, conjugation, inversion, limits, sums, and powers,
plus semidecidability of strict norm comparison.
-/

import P.AdditionalResults.R.RecursiveEnumerabilityClosureAndListTuples

namespace Computable2

open Complex ComplexConjugate

def KernelTestBounds {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def gaussToComplex (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def gaussAdd (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def gaussMul (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def gaussNumSize (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem computable_gaussAdd {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => gaussAdd (s a) (t a) := by
  unfold gaussAdd
  fun_prop

@[fun_prop] theorem computable_gaussMul {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => gaussMul (s a) (t a) := by
  unfold gaussMul
  fun_prop

@[fun_prop] theorem computable_gaussNumSize {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => gaussNumSize (s a) := by
  unfold gaussNumSize
  fun_prop

theorem cast_denom_mul_add (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem gaussToComplex_add (s t : (ℤ × ℤ) × ℕ) : gaussToComplex (gaussAdd s t) = gaussToComplex s + gaussToComplex t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [gaussToComplex, gaussAdd, cast_denom_mul_add]
  push_cast
  field_simp
  ring

theorem gaussToComplex_mul (s t : (ℤ × ℤ) × ℕ) : gaussToComplex (gaussMul s t) = gaussToComplex s * gaussToComplex t := by
  simp only [gaussToComplex, gaussMul, cast_denom_mul_add]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem gaussToComplex_re (t : (ℤ × ℤ) × ℕ) : (gaussToComplex t).re = t.1.1 / (t.2 + 1) := by
  rw [gaussToComplex, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem gaussToComplex_im (t : (ℤ × ℤ) × ℕ) : (gaussToComplex t).im = t.1.2 / (t.2 + 1) := by
  rw [gaussToComplex, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem norm_gaussToComplex_le (t : (ℤ × ℤ) × ℕ) : ‖gaussToComplex t‖ ≤ gaussNumSize t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [gaussToComplex_re, gaussToComplex_im, abs_div, gaussNumSize, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem exists_gauss_near2 (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - gaussToComplex t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have hKPos : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) hKPos.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hKPos.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, gaussToComplex_re, gaussToComplex_im]
  linarith [u z.re, u z.im]

theorem computableComplex_iff : KernelTestBounds f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - gaussToComplex (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem of_scaled_approx {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - gaussToComplex (q (a, n))‖ ≤ c a / 2 ^ n) : KernelTestBounds f := by
  refine computableComplex_iff.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem of_computable_gauss {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : KernelTestBounds fun a => gaussToComplex (t a) :=
  computableComplex_iff.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem re_pos_semidecidable (h : KernelTestBounds f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine (ComputableAlg.rePred_exists_nat_of_computablePred (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (tailComplementSum.pred_nat_lt (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (gaussToComplex (q (x, n))).re := fun n => by
    rw [gaussToComplex_re, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (gaussToComplex (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem norm_le_add_one_of_close {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem norm_mul_sub_le {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem KernelTestBounds.congr6 (h : KernelTestBounds f) (k : ∀ a, f a = g a) : KernelTestBounds g := by
  obtain rfl : f = g := funext k
  exact h

theorem KernelTestBounds.comp (h : KernelTestBounds f) {s : B → A} (hs : Computable s) : KernelTestBounds fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem KernelTestBounds.int {n : A → ℤ} (h : Computable n) : KernelTestBounds fun a => (n a : ℂ) := by
  exact (of_computable_gauss (t := fun a => ((n a, 0), 0)) (by fun_prop)).congr6 fun a => by simp [gaussToComplex]

theorem KernelTestBounds.exists_aux_bound_of_ack_estimates {n : A → ℕ} (h : Computable n) : KernelTestBounds fun a => (n a : ℂ) := by
  exact (KernelTestBounds.int (tailComplementSum.natCast h)).congr6 fun a => by simp

theorem KernelTestBounds.i : KernelTestBounds fun _ : A => I := by
  exact (of_computable_gauss (t := fun _ => ((0, 1), 0)) (by fun_prop)).congr6 fun a => by simp [gaussToComplex]

theorem KernelTestBounds.bound (h : KernelTestBounds f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine ⟨fun x => gaussNumSize (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := norm_gaussToComplex_le (q (x, 0))
  have := norm_le_insert' (f x) (gaussToComplex (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem KernelTestBounds.add (h : KernelTestBounds f) (k : KernelTestBounds g) : KernelTestBounds fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  obtain ⟨q', a', b'⟩ := computableComplex_iff.1 k
  refine of_scaled_approx (q := fun x => gaussAdd (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [gaussToComplex_add, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem KernelTestBounds.neg2 (h : KernelTestBounds f) : KernelTestBounds fun a => -f a := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine computableComplex_iff.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [gaussToComplex]
  push_cast
  ring

theorem KernelTestBounds.sub2 (h : KernelTestBounds f) (k : KernelTestBounds g) : KernelTestBounds fun a => f a - g a := by
  exact (h.add k.neg2).congr6 fun a => (sub_eq_add_neg _ _).symm

theorem KernelTestBounds.mul (h : KernelTestBounds f) (k : KernelTestBounds g) : KernelTestBounds fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  obtain ⟨q', a', b'⟩ := computableComplex_iff.1 k
  refine of_scaled_approx (q := fun x => gaussMul (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := norm_mul_sub_le (b x n) (b' x n) (d₂ x) ((norm_le_add_one_of_close (c₂ x) (b x n)))
  rw [gaussToComplex_mul]
  refine this.trans_eq ?_
  push_cast
  ring

theorem KernelTestBounds.conj (h : KernelTestBounds f) : KernelTestBounds fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine computableComplex_iff.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [gaussToComplex]

theorem KernelTestBounds.ite_guard {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : KernelTestBounds f) (k : KernelTestBounds g) :
    KernelTestBounds fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  obtain ⟨q', a', b'⟩ := computableComplex_iff.1 k
  refine computableComplex_iff.2 ⟨fun x => if p x.1 then q x else q' x,
    tailComplementSum.ite_guard (tailComplementSum.pred_comp hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem KernelTestBounds.rePred_norm_lt (h : KernelTestBounds f) (k : KernelTestBounds g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (re_pos_semidecidable ((k.mul k.conj).sub2 (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem KernelTestBounds.rePred_ne (h : KernelTestBounds f) (k : KernelTestBounds g) : REPred fun a => f a ≠ g a := by
  exact ((KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 0)).rePred_norm_lt (h.sub2 k)).of_eq fun a => by simp [sub_eq_zero]

theorem KernelTestBounds.inv2 (h : KernelTestBounds f) (k : ∀ a, f a ≠ 0) : KernelTestBounds fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := ComputableAlg.rePred_exists_computable_choice ((KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 1)).rePred_norm_lt
    ((h.comp Computable.fst).mul (KernelTestBounds.exists_aux_bound_of_ack_estimates (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := ComputableAlg.rePred_exists_computable_choice (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (of_computable_gauss Computable.snd)).sub2 (KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 1))).mul
      (KernelTestBounds.exists_aux_bound_of_ack_estimates (n := fun x => 2 ^ x.1.2) (by fun_prop))).rePred_norm_lt (KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 1)))
    fun a => by
      have hNormPos := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := exists_gauss_near2 (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * gaussToComplex t - 1 = -(f a.1 * ((f a.1)⁻¹ - gaussToComplex t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine of_scaled_approx q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * gaussToComplex (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - gaussToComplex (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - gaussToComplex (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem KernelTestBounds.of_approx {s : A × ℕ → ℂ} (h : KernelTestBounds s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : KernelTestBounds f := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine of_scaled_approx (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem KernelTestBounds.list_sum {s : A × B → ℂ} (h : KernelTestBounds s) {l : A → List B} (hl : Computable l) :
    KernelTestBounds fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine of_scaled_approx (q := fun x => (l x.1).foldr (fun y t => gaussAdd (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [gaussToComplex]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, gaussToComplex_add, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem KernelTestBounds.list_prod {s : A × B → ℂ} (h : KernelTestBounds s) {l : A → List B} (hl : Computable l) :
    KernelTestBounds fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := computableComplex_iff.1 h
  refine of_scaled_approx (q := fun x => (l x.1).foldr (fun y t => gaussMul (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have hMNonneg : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [gaussToComplex]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, gaussToComplex_mul, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (norm_mul_sub_le (b _ n) i₂ i₁ (norm_le_add_one_of_close u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem KernelTestBounds.sum_range2 {s : A × ℕ → ℂ} (h : KernelTestBounds s) {n : A → ℕ} (hn : Computable n) :
    KernelTestBounds fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.list_sum (tailComplementSum.computable_list_range4 hn)).congr6 fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem KernelTestBounds.pow (h : KernelTestBounds f) {n : A → ℕ} (hn : Computable n) : KernelTestBounds fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).list_prod (tailComplementSum.computable_list_range4 hn)).congr6 fun a => by simp

end Computable2
