/- Reading edition
Develops dominant-constant Taylor conditions on shrinking nested valuation balls, proves
polynomial approximation bounds and root existence inside nested balls, and produces
matching elements in a second valued field for all polynomial evaluations.
-/

import P.AdditionalResults.V.ValueGroupCutRealization

namespace Computable2.PadicBackAndForth

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ}
  {g : L[X]} {z s u ε : L}

variable (w g z s) in
def IsDominantConst : Prop := ∀ i, w ((taylor z g).coeff (i + 1) * s ^ (i + 1)) < w (g.eval z)

theorem IsDominantConst.eval_sub_lt (h : IsDominantConst w g z s) (e0 : ε ≠ 0) (e1 : w ε ≤ 1) (hu : w (u - z) ≤ w (ε * s)) :
    w (g.eval u - g.eval z) < w (ε * g.eval z) := by
  rw [← taylor_eval_sub z, eval_eq_sum_range, Finset.sum_range_succ', taylor_coeff_zero, pow_zero,
    mul_one, add_sub_cancel_right]
  refine w.map_sum_lt (w.ne_zero_iff.2 (mul_ne_zero e0 (ne_zero_of_val_lt (h 0)))) fun i _ => ?_
  rw [mul_comm ε (eval z g), pow_succ]
  refine (val_prod_le_add le_rfl (val_prod_le_add (twice_pow_le (hu.trans (mul_le_of_le_one e1 s)) i) hu)).trans_lt ?_
  convert (mul_lt_mul_iff_right2 e0).2 (h i) using 2
  ring

theorem IsDominantConst.shift (h : IsDominantConst w g z s) (hu : w (u - z) ≤ w s) : IsDominantConst w g u s := by
  intro i
  have e := h.eval_sub_lt one_ne_zero w.map_one.le (by rwa [one_mul])
  rw [one_mul] at e
  rw [w.map_eq_of_sub_lt e, ← sub_add_cancel u z, ← taylor_taylor, taylor_coeff, eval_eq_sum_range,
    Finset.sum_mul]
  refine w.map_sum_lt (w.ne_zero_iff.2 (ne_zero_of_val_lt (h 0))) fun j _ => ?_
  rw [hasseDeriv_coeff, mul_assoc, mul_assoc]
  refine ((mul_le_of_le_one (valuation_natCast_le_one19 _ _) _).trans (val_prod_le_add le_rfl (val_prod_le_add (twice_pow_le hu j) le_rfl))).trans_lt ?_
  rw [← pow_add]
  exact h (j + i)

variable (w) in
structure IsNestedShrinking (s : L → L) : Prop where
  nest : ∀ a b, w (s b) ≤ w (s a) → w (b - a) ≤ w (s a)
  shrink : ∀ a (N : ℕ), N ≠ 0 → ∃ b, w (s b) < w (N * s a)

theorem IsNestedShrinking.exists_newton_start {s : L → L} (hn : IsNestedShrinking w s) {q : ℕ} (q0 : (q : L) ≠ 0) (hWeightLt2 : w q < 1)
    (h1 : ∃ a, IsDominantConst w (derivative g) a (s a)) (h2 : ¬ ∃ a, IsDominantConst w g a (s a)) :
    ∃ a₀, ∀ a, w (s a) ≤ w (s a₀) → w (g.eval a) < w ((taylor a g).coeff 1 * (s a / q)) ∧
      ∀ i, w ((taylor a g).coeff (i + 1) * (s a / q) ^ i) ≤ w ((taylor a g).coeff 1) := by
  obtain ⟨a₁, h1⟩ := h1
  obtain ⟨a₀, h0⟩ := hn.shrink a₁ (g.natDegree.factorial * q)
    (mul_ne_zero (Nat.factorial_ne_zero _) (by rintro rfl; simp at q0))
  refine ⟨a₀, fun a ha => ?_⟩
  have h3 := ha.trans h0.le
  have h4 := h1.shift (hn.nest _ _ (h3.trans (mul_le_of_le_one (valuation_natCast_le_one19 _ _) _)))
  obtain ⟨b, hb⟩ := hn.shrink a 1 one_ne_zero
  have h5 := mt (Exists.intro a) h2
  obtain ⟨t, ht⟩ : ∃ t, s a = t * q := ⟨s a / q, (div_mul_cancel₀ _ q0).symm⟩
  rw [ht] at h3 h5 hb ⊢
  rw [mul_div_cancel_right₀ _ q0]
  rw [Nat.cast_mul, mul_right_comm, mul_le_mul_iff_right2 q0] at h3
  have hd : taylor a (derivative g) = derivative (taylor a g) := by
    simp [taylor_apply, derivative_comp]
  have hCoeffBound : ∀ i, w ((taylor a g).coeff (i + 1) * t ^ i) ≤ w ((taylor a g).coeff 1) := by
    rintro (_ | i)
    · simp
    rcases lt_or_ge g.natDegree (i + 1 + 1) with l | l
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]; simp
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.succ_pos _) l
    have h7 := h4 i
    rw [hd, coeff_derivative, ← taylor_coeff_one] at h7
    have hBound := h3.trans (mul_le_of_le_one (valuation_natCast_le_one19 _ _) _)
    rw [hm, Nat.cast_mul, mul_comm _ (m : L), mul_assoc] at h3
    rw [pow_succ]
    refine (val_prod_le_add le_rfl (val_prod_le_add (twice_pow_le hBound i) (h3.trans (mul_le_of_le_one (valuation_natCast_le_one19 _ _) _)))).trans ?_
    convert h7.le using 2
    push_cast; ring
  refine ⟨?_, hCoeffBound⟩
  obtain ⟨i, hi⟩ := not_forall.1 h5
  refine (not_lt.1 hi).trans_lt (LE.le.trans_lt ?_ (mul_lt_of_lt_one hWeightLt2 (mul_ne_zero
    (taylor_coeff_one a g ▸ ne_zero_of_val_lt (h4 0)) (left_ne_zero_of_mul (right_ne_zero_of_mul (ne_zero_of_val_lt hb))))))
  convert (mul_le_of_le_one (val_natCast_pow_le_one w q i) _).trans (val_prod_le_add (hCoeffBound i) (le_refl (w (t * q)))) using 2 <;> ring

end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u : Valuation k Γ} {s : k → k} {g : k[X]}
  (h : PadicValuationAxioms p O)
  (he : ∀ c d, u c < u d ↔ O.valuation (algebraMap k K c) < O.valuation (algebraMap k K d))
include h he

omit hp in
theorem aeval_sub_eval_lt_of_taylor_dom {a t : k} {N : ℕ} (hN : N ≠ 0) (h1 : IsDominantConst u g a t) (h2 : u (s a) < u (N * t))
    {z : K} (hz : ∀ a, v (z - ι a) ≤ v (ι (s a))) :
    v (aeval z g - ι (g.eval a)) < v (N * ι (g.eval a)) := by
  have h3 : IsDominantConst v (g.map ι) (ι a) (ι t) := fun i => by
    rw [← map_taylor, coeff_map, eval_map_apply, ← map_pow, ← map_mul, ← he]
    exact h1 i
  have := h3.eval_sub_lt (natCast_ne_zero4 h hN) (valuation_natCast_le_one19 _ _) ((hz a).trans (by
    rw [← map_natCast ι, ← map_mul, ← not_lt, ← he]; exact h2.not_gt))
  rwa [eval_map_algebraMap, eval_map_apply] at this

theorem exists_root_in_nested_balls (hn : IsNestedShrinking u s) (hgNe7 : g ≠ 0) (h1 : ∃ a, IsDominantConst u (derivative g) a (s a))
    (h2 : ¬ ∃ a, IsDominantConst u g a (s a)) : ∃ b : K, aeval b g = 0 ∧ ∀ a, v (b - ι a) ≤ v (ι (s a)) := by
  classical
  have le : ∀ {c d}, u c ≤ u d → v (ι c) ≤ v (ι d) := fun h => by rwa [← not_lt, ← he, not_lt]
  obtain ⟨a₀, H⟩ := hn.exists_newton_start (q := p) (fun e => prime_cast_ne_zero2 h (by rw [← map_natCast ι, e, map_zero]))
    (by rw [← u.map_one, he, map_natCast, map_one, map_one]; exact valuation_p_lt_one3 h) h1 h2
  by_contra h3
  simp only [not_exists, not_and, not_forall] at h3
  have := Nonempty.intro a₀
  choose! A hA using h3
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert a₀ ((g.aroots K).toFinset.image A))
    (fun a => u (s a)) (Finset.insert_nonempty _ _)
  obtain ⟨H1, H2⟩ := H a (ha _ (Finset.mem_insert_self _ _))
  obtain ⟨b, hNormEq34, hDistLe39⟩ := exists_root_of_newton h (a := ι a) (g := g.map ι) (s := ι (s a / p))
    (by rwa [← map_taylor, coeff_map, eval_map_apply, ← map_mul, ← he]) fun i => by
      rw [← map_taylor, coeff_map, coeff_map, ← map_pow, ← map_mul]
      exact le (H2 i)
  rw [eval_map_algebraMap] at hDistLe39
  have hScaled := additional_joint_input_proof h hNormEq34
  rw [map_div₀ ι, map_natCast, mul_div_cancel₀ _ (prime_cast_ne_zero2 h)] at hScaled
  have hImageMem := ha (A b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hgNe7, hDistLe39⟩))))
  have := (v).map_add_le (hScaled.trans (le hImageMem)) (le (hn.nest _ _ hImageMem))
  rw [map_sub, sub_add_sub_cancel] at this
  exact hA b hDistLe39 this

end

variable (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O')
  (hs : ∀ c : k, SamePowerClass (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], SamePowerClass (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : IsCountablySaturated O') [Countable k]
include h h' hs hmax hr

theorem exists_similar_image (x : K) : ∃ x' : K', ∀ g : k[X], SamePowerClass (aeval x g) (aeval x' g) := by
  classical
  by_cases hx : ∃ a, x = ι a
  · obtain ⟨a, rfl⟩ := hx
    exact ⟨ι' a, fun g => by simpa only [aeval_algebraMap_apply] using hs _⟩
  by_cases h1 : ∃ a, ∀ c, v (x - ι a) ≠ v (ι c)
  · obtain ⟨a, h1⟩ := h1
    obtain ⟨y', hy⟩ := exists_poly_match_of_new_val h h' hs hmax hr h1
    exact ⟨y' + ι' a, fun g => by
      have := hy (g.comp (X + C a))
      simp only [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] at this
      exact this⟩
  push Not at hx h1
  choose s e using h1
  have s0 : ∀ a, ι (s a) ≠ 0 := fun a e0 => hx a (by simpa [e0, sub_eq_zero] using e a)
  have hn : IsNestedShrinking ((v).comap ι) s := by
    constructor
    · intro a b h1
      have := (v).map_sub_le (e a).le ((e b).trans_le h1)
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    · intro a N hN
      obtain ⟨c, hc⟩ := approx h hN (a := (x - ι a) / ι (s a))
        (by rw [map_div₀, e, div_self ((v).ne_zero_iff.2 (s0 a))])
      refine ⟨a + c * s a, (e _).symm.trans_lt ?_⟩
      rw [← mul_lt_mul_iff_right2 (s0 a), sub_mul, div_mul_cancel₀ _ (s0 a), sub_sub] at hc
      simpa only [Valuation.comap_apply, map_add ι, map_mul ι, map_natCast] using hc
  have he : ∀ c d, (v).comap ι c < (v).comap ι d ↔ v (ι c) < v (ι d) := fun _ _ => Iff.rfl
  have hComapLtIff : ∀ c d, (v).comap ι c < (v).comap ι d ↔ _ := valuation_lt_iff h h' hs
  have hAux : ∀ {g : k[X]} {z : K} {z' : K'}, (g ≠ 0 → ∃ a, IsDominantConst ((v).comap ι) g a (s a)) →
      (∀ a, v (z - ι a) ≤ v (ι (s a))) → (∀ a, v' (z' - ι' a) ≤ v' (ι' (s a))) →
      SamePowerClass (aeval z g) (aeval z' g) := by
    intro g z z' hg hz hz'
    rcases eq_or_ne g 0 with rfl | hgNe7
    · simpa using same_power_class_zero
    obtain ⟨a, ha⟩ := hg hgNe7
    refine same_power_class_of_approx h h' fun N hN => ?_
    have N2 := pow_ne_zero 2 hN
    obtain ⟨b, hb⟩ := hn.shrink a _ N2
    have h2 := ha.shift (hn.nest _ _ (hb.le.trans (mul_le_of_le_one (valuation_natCast_le_one19 _ _) _)))
    simp only [← Nat.cast_pow]
    exact ⟨_, _, hs _, aeval_sub_eval_lt_of_taylor_dom h he N2 h2 hb hz, aeval_sub_eval_lt_of_taylor_dom h' hComapLtIff N2 h2 hb hz'⟩
  have all : ∀ (n : ℕ) (g : k[X]), g.natDegree = n → g ≠ 0 → ∃ a, IsDominantConst ((v).comap ι) g a (s a) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih
    rintro g rfl hgNe7
    by_cases d0 : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero d0] at hgNe7 ⊢
      exact ⟨0, fun i => by simpa [zero_lt_iff] using hgNe7⟩
    have := h.char
    have := (ι).charZero
    have h1 := ih _ (natDegree_derivative_lt d0) _ rfl
      (mt natDegree_eq_zero_of_derivative_eq_zero d0)
    by_contra h2
    obtain ⟨b, hNormEq34, hDistLe39⟩ := exists_root_in_nested_balls h he hn hgNe7 h1 h2
    obtain ⟨b', hbBall, hbRoot⟩ := exists_root_in_nested_balls h' hComapLtIff hn hgNe7 h1 h2
    obtain ⟨a, rfl⟩ := hmax b b' ⟨g, hgNe7, hNormEq34⟩ fun q => by
      rw [← EuclideanDomain.div_add_mod q g, map_add, map_add, map_mul, map_mul, hNormEq34, hbBall, zero_mul,
        zero_mul, zero_add, zero_add]
      exact hAux (ih _ (natDegree_mod_lt q d0) _ rfl) hDistLe39 hbRoot
    obtain ⟨c, hc⟩ := hn.shrink a 1 one_ne_zero
    have := (v).map_sub_le (e c).le (hDistLe39 c)
    rw [sub_sub_sub_cancel_right, e] at this
    rw [Nat.cast_one, one_mul] at hc
    exact hc.not_ge this
  obtain ⟨x', H⟩ := exists_of_finite_satisfiable hr (I := k) (fun a => X - C (ι' a)) (fun a => C (ι' (s a) / p))
    (fun _ => 1) (fun _ => 1) fun S => by
      obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert 0 S) (fun a => (v).comap ι (s a))
        (Finset.insert_nonempty _ _)
      refine ⟨ι' a, fun i hi => ⟨?_, _, pow_one _⟩⟩
      rw [eval_sub, eval_X, eval_C, eval_C, ← map_sub]
      refine ((valuation_le_iff2 h h' hs _ _).1 (hn.nest _ _ (ha i (Finset.mem_insert_of_mem hi)))).trans_lt ?_
      have := val_prime_mul_lt h' (div_ne_zero (mt (hs _).1.2 (s0 i)) (prime_cast_ne_zero2 h'))
      rwa [mul_div_cancel₀ _ (prime_cast_ne_zero2 h')] at this
  refine ⟨x', fun g => hAux (all _ g rfl) (fun a => (e a).le) fun a => ?_⟩
  have := additional_joint_input_proof h' (H a).1
  rwa [eval_sub, eval_X, eval_C, eval_C, mul_div_cancel₀ _ (prime_cast_ne_zero2 h')] at this

end Computable2.PadicBackAndForth
