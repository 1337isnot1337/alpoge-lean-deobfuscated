/- Reading edition
Builds a lexicographic ℝ×ℤ valuation group and Gauss-type valuations over ℂ_p, then shows
that an approximate p-adic logarithm l yields a valuation-bounded map δ on F with δ(z−a)=0
and δ(t)=t·l(t).
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace centered_path_approximation_exists

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem mk_ne_zero2 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_mul_mk2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_le_mk_iff5 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem eq_mk_dim_neg_order4 {γ : Γ} (h : γ ≠ 0) : γ = mk (size2 γ) (-secondaryOrder γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, size2, secondaryOrder]

theorem path_approximation_of_close2 {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : IsApproximateDerivation2 p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : IsApproximateDerivation2 p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp

end centered_path_approximation_exists

namespace centered_path_approximation_exists

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem valuation_algebra_map_eq_mk2 (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [eq_mk_dim_neg_order4 h0, hn, hr, neg_zero]

theorem valuation_le_prime_mul_of_norm_le (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have hCastEq18 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [hCastEq18, valuation_algebra_map_eq_mk2 v hr hn hx, valuation_algebra_map_eq_mk2 v hr hn hp0, valuation_algebra_map_eq_mk2 v hr hn ht, mk_mul_mk2, mk_le_mk_iff5]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem exists_path_approximation_vanishing_on_shift (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : IsApproximateDerivation2 p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (hZNe6 : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, IsApproximateDerivation2 p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
      ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
  classical
  let δ : F → F := fun g => if hg : ∃ t, algebraMap (PadicAlgCl p) F t = g then
      algebraMap _ F (hg.choose * l hg.choose)
    else if g = z - algebraMap _ F a then 0 else δ' g
  have hcst : ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
    intro t
    have hg : ∃ s, algebraMap (PadicAlgCl p) F s = algebraMap _ F t := ⟨t, rfl⟩
    have hs : hg.choose = t := (algebraMap (PadicAlgCl p) F).injective hg.choose_spec
    simp [δ]
  have hnot : ¬ ∃ t, algebraMap (PadicAlgCl p) F t = z - algebraMap _ F a := by
    rintro ⟨t, ht⟩
    apply hz
    have : z = algebraMap (PadicAlgCl p) F (t + a) := by
      rw [map_add, ht]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hDeltaZero : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, path_approximation_of_close2 v δ δ' h ?_ ?_, hDeltaZero, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [hDeltaZero, zero_sub, Valuation.map_neg]
        exact hZNe6
      · simp [δ, hg, hg2]
  · have hCastEq18 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [hCastEq18, hcst, ← map_sub]
    rw [← hCastEq18]
    have := valuation_le_prime_mul_of_norm_le v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← hCastEq18] at this
    exact this

end centered_path_approximation_exists

namespace centered_path_approximation_exists

abbrev PadicClosure (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : PadicClosure p) (P : (PadicClosure p)[X]) : (PadicClosure p)[X] := P.comp (X + C a)

def centeredWeightedPolynomialValue {p : ℕ} [Fact p.Prime] (a : PadicClosure p) (t : Bool) (s : ℝ) (k : ℤ) (P : (PadicClosure p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def isApproxPadicLog (p : ℕ) [Fact p.Prime] (l : PadicClosure p → PadicClosure p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicClosure p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicClosure p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicClosure p)‖

def logTwistPoly {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b : PadicClosure p) (P : (PadicClosure p)[X]) : (PadicClosure p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem norm_add_le_max2 {p : ℕ} [Fact p.Prime] (x y : PadicClosure p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_finset_sum_le_sup {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → PadicClosure p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max2 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem ex_add4 {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (A B : (PadicClosure p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem ex_mul2 {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (A B : (PadicClosure p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem ex_sub {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (A B : (PadicClosure p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem logTwistPoly_ex_eq {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b : PadicClosure p)
    (P : (PadicClosure p)[X]) (n : ℕ) :
    (ex b (logTwistPoly l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (logTwistPoly l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, logTwistPoly, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem logTwistPoly_const {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b c : PadicClosure p) :
    logTwistPoly l b (C c) = C (c * l c) := by
  simp only [logTwistPoly, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem mk_le_mk_of_le {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mk_mul_mk_eq (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem gaussValuation_const {p : ℕ} [Fact p.Prime] (b c : PadicClosure p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    centeredWeightedPolynomialValue b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [centeredWeightedPolynomialValue, ex, C_comp, Polynomial.support_C hc]

theorem gaussValuation_mul {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (s : ℝ) (k : ℤ) (P : (PadicClosure p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ centeredWeightedPolynomialValue b true s k P := by
  unfold centeredWeightedPolynomialValue
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem gaussValuation_add_le {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (s : ℝ) (k : ℤ) (P : (PadicClosure p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    centeredWeightedPolynomialValue b true s k P ≤ T := by
  unfold centeredWeightedPolynomialValue
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem gaussValuation_monomial {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : PadicClosure p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : PadicClosure p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : PadicClosure p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : PadicClosure p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mk_mul_mk_eq, zero_add]
  apply mk_le_mk_of_le
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem ne_zero_of_norm_le_mul_of_ne_zero {p : ℕ} [Fact p.Prime] {e a : PadicClosure p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem approxLog_mul_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) {ι : Type*}
    (s : Finset ι) (f : ι → PadicClosure p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : PadicClosure p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_finset_sum_le_sup s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (norm_add_le_max2 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem approxLog_add_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (A B : (PadicClosure p)[X]) :
    centeredWeightedPolynomialValue b true s k (logTwistPoly l b (A + B) - logTwistPoly l b A - logTwistPoly l b B) ≤
      mk (Real.log ‖(p : PadicClosure p)‖) 0 * max (centeredWeightedPolynomialValue b true s k A) (centeredWeightedPolynomialValue b true s k B) := by
  refine gaussValuation_add_le b s k _ _ fun n hn => ?_
  have hc : (ex b (logTwistPoly l b (A + B) - logTwistPoly l b A - logTwistPoly l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [ex_mul2, coeff_sub, logTwistPoly_ex_eq, ex_add4, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := ne_zero_of_norm_le_mul_of_ne_zero hn hb
    refine (gaussValuation_monomial s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((gaussValuation_mul b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := ne_zero_of_norm_le_mul_of_ne_zero hn hb
    refine (gaussValuation_monomial s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((gaussValuation_mul b s k A n hA).trans (le_max_left _ _)) _

theorem approxLog_norm_le {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l)
    (a h : ℕ → PadicClosure p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : PadicClosure p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (norm_add_le_max2 _ _).trans (max_le ?_ ?_)
  · exact approxLog_mul_bound l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_finset_sum_le_sup S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem approxLog_pow_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (A H : (PadicClosure p)[X]) :
    centeredWeightedPolynomialValue b true s k (logTwistPoly l b (A * H) - A * logTwistPoly l b H - logTwistPoly l b A * H) ≤
      mk (Real.log ‖(p : PadicClosure p)‖) 0 * (centeredWeightedPolynomialValue b true s k A * centeredWeightedPolynomialValue b true s k H) := by
  refine gaussValuation_add_le b s k _ _ fun n hn => ?_
  have hc : (ex b (logTwistPoly l b (A * H) - A * logTwistPoly l b H - logTwistPoly l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [ex_mul2, coeff_sub, logTwistPoly_ex_eq, ex_sub, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := approxLog_norm_le l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have hCoeffProdNe : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := ne_zero_of_norm_le_mul_of_ne_zero hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul hCoeffProdNe
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul hCoeffProdNe
  refine (gaussValuation_monomial s k n _ _ hn hCoeffProdNe hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mk_mul_mk_eq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (gaussValuation_mul b s k A _ hA) (gaussValuation_mul b s k H _ hH)

end centered_path_approximation_exists

namespace centered_path_approximation_exists

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem valuation_aeval_le_one5 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = centeredWeightedPolynomialValue a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hRhoNeZero10 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ hRhoNeZero10]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.ultrametric2 a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold centeredWeightedPolynomialValue
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, valuation_algebra_map_eq_mk2 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem derivation_eval_shift {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, valuation_algebra_map_eq_mk2 _ (H.real a ρ) (H.norm a ρ) hp0]

def evalPolynomialVariation (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (logTwistPoly l a P)

theorem logDeriv_bound_of_approxLog {l : PadicAlgCl p → PadicAlgCl p} (hl : isApproxLog p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (evalPolynomialVariation l a z (A + B) - evalPolynomialVariation l a z A - evalPolynomialVariation l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : evalPolynomialVariation l a z (A + B) - evalPolynomialVariation l a z A - evalPolynomialVariation l a z B =
      aeval z (logTwistPoly l a (A + B) - logTwistPoly l a A - logTwistPoly l a B) := by
    simp [evalPolynomialVariation, map_sub]
  rw [e, valuation_aeval_le_one5 H hA, valuation_aeval_le_one5 H hA, valuation_aeval_le_one5 H hA, derivation_eval_shift H a ρ]
  exact approxLog_add_bound l hl a _ 0 A B

theorem logDeriv_valuation_bound {l : PadicAlgCl p → PadicAlgCl p} (hl : isApproxLog p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (evalPolynomialVariation l a z (A * B) - aeval z A * evalPolynomialVariation l a z B - evalPolynomialVariation l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : evalPolynomialVariation l a z (A * B) - aeval z A * evalPolynomialVariation l a z B - evalPolynomialVariation l a z A * aeval z B =
      aeval z (logTwistPoly l a (A * B) - A * logTwistPoly l a B - logTwistPoly l a A * B) := by
    simp [evalPolynomialVariation, map_sub, map_mul]
  rw [e, valuation_aeval_le_one5 H hA, valuation_aeval_le_one5 H hA, valuation_aeval_le_one5 H hA, derivation_eval_shift H a ρ]
  exact approxLog_pow_bound l hl a _ 0 A B

theorem logTwistEval_shift (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    evalPolynomialVariation l a z (C t) = algebraMap _ F (t * l t) := by
  simp [evalPolynomialVariation, logTwistPoly_const]

end centered_path_approximation_exists

namespace centered_path_approximation_exists

abbrev PadicRatFunc (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem valuation_prime_eq_mk_log_norm {p : ℕ} [Fact p.Prime] (b : PadicClosure p) (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) :
    w (p : PadicRatFunc p) = mk (Real.log ‖(p : PadicClosure p)‖) 0 := by
  have hp : (p : PadicClosure p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : PadicRatFunc p) = algebraMap (PadicClosure p)[X] (PadicRatFunc p) (C (p : PadicClosure p)) := by simp
  rw [e, hw, gaussValuation_const b _ s k hp]


def ratFuncVariation {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b : PadicClosure p) (g : PadicRatFunc p) : PadicRatFunc p :=
  (algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom * algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b g.num) -
    algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b g.denom)) /
    algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom ^ 2

def logTwistCombination {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b : PadicClosure p) (A B : (PadicClosure p)[X]) : PadicRatFunc p :=
  (algebraMap (PadicClosure p)[X] (PadicRatFunc p) B * algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b A) -
    algebraMap (PadicClosure p)[X] (PadicRatFunc p) A * algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b B)) /
    algebraMap (PadicClosure p)[X] (PadicRatFunc p) B ^ 2

theorem logTwistPoly_ratFunc_eq {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (b : PadicClosure p) (g : PadicRatFunc p) :
    ratFuncVariation l b g = logTwistCombination l b g.num g.denom := rfl

theorem valuation_div_le_mul_of_div_eq {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem quotient_rule_identity {F : Type*} [Field F] (x y h coeffX derivDenomB crossTerm6 derivNumerA errY : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * derivNumerA - x * h * errY) / (y * h) ^ 2 - (y * coeffX - x * derivDenomB) / y ^ 2 =
      (derivNumerA - x * crossTerm6 - coeffX * h) / (y * h) - x * (errY - y * crossTerm6 - derivDenomB * h) / (y * (y * h)) := by
  field_simp
  ring

theorem approxLog_sum_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p) (s : ℝ)
    (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P)
    (X Y H : (PadicClosure p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (logTwistCombination l b (X * H) (Y * H) - logTwistCombination l b X Y) ≤
      w (p : PadicRatFunc p) *
        w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X / algebraMap (PadicClosure p)[X] (PadicRatFunc p) Y) := by
  have hY' : algebraMap (PadicClosure p)[X] (PadicRatFunc p) Y ≠ 0 := by simpa using hY
  have hHNeZero : algebraMap (PadicClosure p)[X] (PadicRatFunc p) H ≠ 0 := by simpa using hH
  have hm := approxLog_pow_bound l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold logTwistCombination
  rw [map_mul, map_mul, quotient_rule_identity _ _ _ _ _ _ _ _ hY' hHNeZero]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine valuation_div_le_mul_of_div_eq _ _ _ (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X * algebraMap (PadicClosure p)[X] (PadicRatFunc p) H)
      _ _ ?_ (by field_simp)
    rw [valuation_prime_eq_mk_log_norm b s k w hw, map_mul]
    exact hm X H
  · refine valuation_div_le_mul_of_div_eq _ _ _ (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X *
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) Y * algebraMap (PadicClosure p)[X] (PadicRatFunc p) H)) _ _ ?_ (by field_simp)
    rw [valuation_prime_eq_mk_log_norm b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X) * (mk (Real.log ‖(p : PadicClosure p)‖) 0 *
          (w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) Y) *
            w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem valuation_three_term_le {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y numerB errSecond : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = numerB) (h2 : t2 / y = errSecond) :
    v (e / y) ≤ c * max (v numerB) (v errSecond) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (valuation_div_le_mul_of_div_eq v c e t2 y errSecond h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (valuation_div_le_mul_of_div_eq v c e t1 y numerB h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem approxLog_ex_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p) (s : ℝ)
    (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) (A B : (PadicClosure p)[X]) (hB : B ≠ 0) :
    w (logTwistCombination l b A B -
        ratFuncVariation l b (algebraMap (PadicClosure p)[X] (PadicRatFunc p) A / algebraMap (PadicClosure p)[X] (PadicRatFunc p) B)) ≤
      w (p : PadicRatFunc p) *
        w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) A / algebraMap (PadicClosure p)[X] (PadicRatFunc p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (PadicClosure p)[X] (PadicRatFunc p) A / algebraMap (PadicClosure p)[X] (PadicRatFunc p) B)
  have hB' : algebraMap (PadicClosure p)[X] (PadicRatFunc p) B ≠ 0 := by simpa using hB
  have hNumDivDenom := RatFunc.num_div_denom
    (algebraMap (PadicClosure p)[X] (PadicRatFunc p) A / algebraMap (PadicClosure p)[X] (PadicRatFunc p) B)
  set g := algebraMap (PadicClosure p)[X] (PadicRatFunc p) A / algebraMap (PadicClosure p)[X] (PadicRatFunc p) B with hg
  have hM' : algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom ≠ 0 := by simpa using hM
  have hCrossMul : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (PadicClosure p)[X] (PadicRatFunc p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at hNumDivDenom
    exact hNumDivDenom.symm
  have e : logTwistCombination l b A B - ratFuncVariation l b g =
      -(logTwistCombination l b (A * g.denom) (B * g.denom) - logTwistCombination l b A B) +
        (logTwistCombination l b (g.num * B) (g.denom * B) - logTwistCombination l b g.num g.denom) := by
    rw [logTwistPoly_ratFunc_eq, hCrossMul, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact approxLog_sum_bound l hl b s k w hw A B g.denom hB hM
  · have := approxLog_sum_bound l hl b s k w hw g.num g.denom B hM hB
    rwa [hNumDivDenom] at this

theorem derivative_identity_main {F : Type*} [Field F] (a denomB5 c e derivA3 derivB derivNumer de numDeriv derivSum2 derivProdB denomDeriv : F)
    (hb : denomB5 ≠ 0) (he : e ≠ 0) :
    ((denomB5 * e) * numDeriv - (a * e + c * denomB5) * denomDeriv) / (denomB5 * e) ^ 2 - (denomB5 * derivA3 - a * derivB) / denomB5 ^ 2 -
        (e * derivNumer - c * de) / e ^ 2 =
      (numDeriv - derivSum2 - derivProdB) / (denomB5 * e) + (derivSum2 - a * de - derivA3 * e) / (denomB5 * e) +
        (derivProdB - c * derivB - derivNumer * denomB5) / (denomB5 * e) -
        (a * e + c * denomB5) * (denomDeriv - denomB5 * de - derivB * e) / ((denomB5 * e) * (denomB5 * e)) := by
  field_simp
  ring

theorem derivative_identity_aux {F : Type*} [Field F] (a denomB5 c e derivA3 derivB derivNumer de derivProd denomDeriv : F)
    (hb : denomB5 ≠ 0) (he : e ≠ 0) :
    ((denomB5 * e) * derivProd - (a * c) * denomDeriv) / (denomB5 * e) ^ 2 - a / denomB5 * ((e * derivNumer - c * de) / e ^ 2) -
        c / e * ((denomB5 * derivA3 - a * derivB) / denomB5 ^ 2) =
      (derivProd - a * derivNumer - derivA3 * c) / (denomB5 * e) -
        (a * c) * (denomDeriv - denomB5 * de - derivB * e) / ((denomB5 * e) * (denomB5 * e)) := by
  field_simp
  ring

theorem gaussValuation_logTwist_le {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) (x : PadicRatFunc p) (X H : (PadicClosure p)[X]) :
    w (x * (algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b (X * H)) -
        algebraMap (PadicClosure p)[X] (PadicRatFunc p) X * algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b H) -
        algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b X) * algebraMap (PadicClosure p)[X] (PadicRatFunc p) H)) ≤
      w (p : PadicRatFunc p) *
        w (x * (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X * algebraMap (PadicClosure p)[X] (PadicRatFunc p) H)) := by
  have hm := approxLog_pow_bound l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [valuation_prime_eq_mk_log_norm b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : PadicClosure p)‖) 0 *
        (w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X) *
          w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X)]
      exact mul_left_comm _ _ _

theorem gaussValuation_logTwist_mul {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) (X H : (PadicClosure p)[X]) :
    w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b (X + H)) -
        algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b X) - algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b H)) ≤
      w (p : PadicRatFunc p) * max (w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) X))
        (w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) H)) := by
  have ha := approxLog_add_bound l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [valuation_prime_eq_mk_log_norm b s k w hw]

theorem gaussValuation_logTwist_add {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) (g h : PadicRatFunc p) :
    w (ratFuncVariation l b (g + h) - ratFuncVariation l b g - ratFuncVariation l b h) ≤
      w (p : PadicRatFunc p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom ≠ 0 := by simpa using hB
  have hDenomNe24 : algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (PadicClosure p)[X] (PadicRatFunc p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (PadicClosure p)[X] (PadicRatFunc p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := approxLog_ex_bound l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : ratFuncVariation l b (g + h) - ratFuncVariation l b g - ratFuncVariation l b h =
      -(logTwistCombination l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - ratFuncVariation l b (g + h)) +
        (logTwistCombination l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          logTwistCombination l b g.num g.denom - logTwistCombination l b h.num h.denom) := by
    rw [logTwistPoly_ratFunc_eq l b g, logTwistPoly_ratFunc_eq l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [logTwistCombination]
  rw [map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) g.denom h.denom,
    map_add (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) g.num h.denom,
    map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) h.num g.denom,
    derivative_identity_main _ _ _ _ _ _ _ _ _ (algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b (g.num * h.denom)))
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) (logTwistPoly l b (h.num * g.denom))) _ hB' hDenomNe24]
  have hGRatioEq : algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom /
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom * algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have hHRatioEq : algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom /
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom * algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := gaussValuation_logTwist_mul l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) g.num h.denom,
      map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) h.num g.denom] at ha
    exact valuation_three_term_le _ _ _ _ _ _ _ _ ha hGRatioEq hHRatioEq
  · have hm := gaussValuation_logTwist_le l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_le_mul_of_div_eq _ _ _ _ _ _ hm hGRatioEq).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := gaussValuation_logTwist_le l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_le_mul_of_div_eq _ _ _ _ _ _ hm hHRatioEq).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := gaussValuation_logTwist_le l hl b s k w hw
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom +
        algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom) g.denom h.denom
    refine (valuation_div_le_mul_of_div_eq _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem gaussValuation_logTwist_ex {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) (g h : PadicRatFunc p) :
    w (ratFuncVariation l b (g * h) - g * ratFuncVariation l b h - h * ratFuncVariation l b g) ≤
      w (p : PadicRatFunc p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom ≠ 0 := by simpa using hB
  have hDenomNe24 : algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom ≠ 0 := by simpa using hE
  have hProdNormLt : algebraMap (PadicClosure p)[X] (PadicRatFunc p) (g.num * h.num) /
      algebraMap (PadicClosure p)[X] (PadicRatFunc p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := approxLog_ex_bound l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [hProdNormLt] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : ratFuncVariation l b (g * h) - g * ratFuncVariation l b h - h * ratFuncVariation l b g =
      -(logTwistCombination l b (g.num * h.num) (g.denom * h.denom) - ratFuncVariation l b (g * h)) +
        (logTwistCombination l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.num / algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.denom *
            logTwistCombination l b h.num h.denom -
          algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.num / algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.denom *
            logTwistCombination l b g.num g.denom) := by
    rw [hg, hh, logTwistPoly_ratFunc_eq l b g, logTwistPoly_ratFunc_eq l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [logTwistCombination]
  rw [map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) g.denom h.denom,
    map_mul (algebraMap (PadicClosure p)[X] (PadicRatFunc p)) g.num h.num,
    derivative_identity_aux _ _ _ _ _ _ _ _ _ _ hB' hDenomNe24]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := gaussValuation_logTwist_le l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine valuation_div_le_mul_of_div_eq _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := gaussValuation_logTwist_le l hl b s k w hw
      (algebraMap (PadicClosure p)[X] (PadicRatFunc p) g.num * algebraMap (PadicClosure p)[X] (PadicRatFunc p) h.num) g.denom h.denom
    refine valuation_div_le_mul_of_div_eq _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem gaussValuation_logTwist_ratio {p : ℕ} [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p)
    (s : ℝ) (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) :
    w (ratFuncVariation l b (p : PadicRatFunc p) - p) ≤
      w (p : PadicRatFunc p) * w (p : PadicRatFunc p) := by
  have hp0 : (p : PadicClosure p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (PadicClosure p)[X] (PadicRatFunc p) (C (p : PadicClosure p)) / algebraMap (PadicClosure p)[X] (PadicRatFunc p) 1 =
      (p : PadicRatFunc p) := by simp
  have hR := approxLog_ex_bound l hl b s k w hw (C (p : PadicClosure p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : logTwistCombination l b (C (p : PadicClosure p)) 1 - (p : PadicRatFunc p) =
      algebraMap (PadicClosure p)[X] (PadicRatFunc p) (C ((p : PadicClosure p) * (l p - 1 - l 1))) := by
    unfold logTwistCombination
    rw [← C_1, logTwistPoly_const, logTwistPoly_const]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : ratFuncVariation l b (p : PadicRatFunc p) - p =
      -(logTwistCombination l b (C (p : PadicClosure p)) 1 - ratFuncVariation l b (p : PadicRatFunc p)) +
        (logTwistCombination l b (C (p : PadicClosure p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, valuation_prime_eq_mk_log_norm b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : PadicClosure p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : PadicClosure p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_add_le_max2 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : PadicClosure p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [centeredWeightedPolynomialValue, ex]
  rw [gaussValuation_const b _ s k he]
  have hb : ‖(p : PadicClosure p) * (l p - 1 - l 1)‖ ≤ ‖(p : PadicClosure p)‖ * ‖(p : PadicClosure p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using gaussValuation_monomial s k 0 _ _ he hp0 hb

theorem gaussValuation_logTwist_main (p : ℕ) [Fact p.Prime] (l : PadicClosure p → PadicClosure p) (hl : isApproxPadicLog p l) (b : PadicClosure p) (s : ℝ)
    (k : ℤ) (w : Valuation (PadicRatFunc p) Γ)
    (hw : ∀ P, w (algebraMap (PadicClosure p)[X] (PadicRatFunc p) P) = centeredWeightedPolynomialValue b true s k P) : IsApproximateDerivation2 p (w) (ratFuncVariation l b) :=
  ⟨gaussValuation_logTwist_add l hl b s k w hw, gaussValuation_logTwist_ex l hl b s k w hw, gaussValuation_logTwist_ratio l hl b s k w hw⟩


end centered_path_approximation_exists

namespace centered_path_approximation_exists

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem aeval_nonZeroDivisors_le {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def ratFuncEvalHom {z : F} (hz : Transcendental (PadicAlgCl p) z) : PadicRatFunc p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (aeval_nonZeroDivisors_le hz)

theorem ratFuncLift_algebraMap_eq {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    ratFuncEvalHom hz (algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (aeval_nonZeroDivisors_le hz) P 1
  simpa [ratFuncEvalHom] using this

theorem logDeriv_ratFunc_bound {l : PadicAlgCl p → PadicAlgCl p} (hl : isApproxLog p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : AdmissibleRadius c a ρ) :
    IsApproximateDerivation2 p ((H.v a ρ).comap (ratFuncEvalHom hz).toRingHom) (ratFuncVariation l a) :=
  gaussValuation_logTwist_main p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (ratFuncLift_algebraMap_eq hz P)).trans (valuation_aeval_le_one5 H hA P))

end centered_path_approximation_exists

namespace centered_path_approximation_exists

theorem mul_le_mul_four {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def boundedDerivProp {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem boundedDeriv_add {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ boundedDerivProp φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem boundedDeriv_mul {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : boundedDerivProp φ g P ≠ 0 := by
  intro h
  have h1 := boundedDeriv_add φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem boundedDeriv_sub {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    boundedDerivProp φ g 0 = 0 := by
  simp only [boundedDerivProp, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem boundedDeriv_neg {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = boundedDerivProp φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < boundedDerivProp φ g P := by
  obtain ⟨n0, hN0Mem, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = boundedDerivProp φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨hN0Mem, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (boundedDeriv_add φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact boundedDeriv_mul φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem boundedDeriv_one {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    boundedDerivProp φ g (P + Q) ≤ max (boundedDerivProp φ g P) (boundedDerivProp φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (boundedDeriv_add φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (boundedDeriv_add φ g P n).trans (le_max_left _ _)

theorem boundedDeriv_zero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    boundedDerivProp φ g (P * Q) ≤ boundedDerivProp φ g P * boundedDerivProp φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (boundedDeriv_add φ g P x.1) (boundedDeriv_add φ g Q x.2)

theorem boundedDeriv_div {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    boundedDerivProp φ g (P * Q) = boundedDerivProp φ g P * boundedDerivProp φ g Q := by
  by_cases hP : P = 0
  · simp [hP, boundedDeriv_sub]
  by_cases hQ : Q = 0
  · simp [hQ, boundedDeriv_sub]
  refine le_antisymm (boundedDeriv_zero φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := boundedDeriv_neg φ hg P hP
  obtain ⟨j, hj, hj'⟩ := boundedDeriv_neg φ hg Q hQ
  have hA := boundedDeriv_mul φ hg hP
  have hB := boundedDeriv_mul φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have hProdNormLt : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, hProdNormLt, hs, hProdNormLt, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mul_le_mul_four (hi' _ h) (boundedDeriv_add φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (boundedDerivProp φ g P)]
      exact mul_le_mul_four (hj' _ (by omega)) (boundedDeriv_add φ g P _) hA
  calc boundedDerivProp φ g P * boundedDerivProp φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, hProdNormLt, hi, hj]
    _ ≤ boundedDerivProp φ g (P * Q) := boundedDeriv_add φ g _ _

def derivOperatorBound {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := boundedDerivProp φ g
  map_zero' := boundedDeriv_sub φ g
  map_one' := by
    show boundedDerivProp φ g 1 = 1
    rw [boundedDerivProp, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := boundedDeriv_div φ hg
  map_add_le_max' := boundedDeriv_one φ g


end centered_path_approximation_exists

namespace centered_path_approximation_exists

def specializeReciprocalCoordinates {p : ℕ} [Fact p.Prime] (c : PadicClosure p) (A : MvPolynomial (Fin 3) (PadicClosure p)) : (PadicRatFunc p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : PadicRatFunc p),
    Polynomial.C (algebraMap (PadicClosure p) (PadicRatFunc p) c / RatFunc.X), Polynomial.X] A

def polynomialChainRuleValue {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : PadicRatFunc p →+* F) (δ0 : PadicRatFunc p → PadicRatFunc p)
    (η s : F) (E : (PadicRatFunc p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure ValuedEvalFrame (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  val_le_norm : ∀ E, w (ev E) ≤ N E
  map_zero13 : N 0 = 0
  sub4 : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  div5 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def quotientVariation {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem boundedDeriv_pow {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : boundedDerivProp φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, boundedDeriv_sub, φ.map_zero]
  · rw [boundedDerivProp, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace basic_bound_of_frame

theorem valuation_algebraMap_le_of_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    {α : PadicAlgCl p} (hα : InOpenDiscOrAnnulus c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, hPlace⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have hNonzero : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [eq_mk_dim_neg_order4 hNonzero, hlg, hPlace, one, neg_zero]
  · have hNonzero : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [secondaryOrder] at h1
    rw [eq_mk_dim_neg_order4 hNonzero, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [mk_le_mk_iff5] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem one_add_ne_zero_of_norm_lt_one {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem valuation_algebraMap_eq_of_norm_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : Hypotheses2 D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, InOpenDiscOrAnnulus c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, hWitness, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, InOpenDiscOrAnnulus c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ h = 1) ∧ ∀ a, InOpenDiscOrAnnulus c a → H.u a h = 1 := by
    intro h hWitness hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact hWitness a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have hValBound34 := (valuation_algebraMap_le_of_norm H ha).1 _ (one_add_ne_zero_of_norm_lt_one ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← hValBound34]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, hValBound34]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have hPFactor : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have hQFactor : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [hPFactor, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [hQFactor, h, mul_zero])
    have hEvalGcdNe : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have hQuotEq : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have hEvalPFactor : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← hPFactor]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← hQFactor]
      rw [hEvalPFactor, aQ, mul_left_comm, mul_div_mul_left _ _ hEvalGcdNe]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [hQuotEq]
    exact key _ hWitness hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := hWitness a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have hValBound34 := (valuation_algebraMap_le_of_norm H ha).1 _ (one_add_ne_zero_of_norm_lt_one ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, hValBound34] at htu
      exact lt_irrefl _ htu

theorem integral_coeffs_add {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem integral_coeffs_mul {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem integral_coeffs_sub {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem valuation_aeval_le_one10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ compare_of_coordinate_dependence z c η) (hb : b ∈ compare_of_coordinate_dependence z c η) : a * b ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hDenomNe23, rfl⟩ := hb
  refine ⟨A * A', B * B', integral_coeffs_add hA hA', integral_coeffs_add hB hB',
    integral_coeffs_sub hB0 hDenomNe23, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem valuation_aeval_mul_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ compare_of_coordinate_dependence z c η) (hb : b ∈ compare_of_coordinate_dependence z c η) : a + b ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hDenomNe23, rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', hDenomNe23, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', integral_coeffs_mul (integral_coeffs_add hA hB')
    (integral_coeffs_add hB hA'), integral_coeffs_add hB hB',
    integral_coeffs_sub hB0 hDenomNe23, ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem valuation_aeval_sub_le3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [MvPolynomial.coeff_zero_one, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem valuation_coord_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ compare_of_coordinate_dependence z c η := by
  have h := valuation_aeval_sub_le3 (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem valuation_eval_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ compare_of_coordinate_dependence z c η := by
  have h := valuation_aeval_sub_le3 (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem valuation_eval_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ compare_of_coordinate_dependence z c η := by
  have h := valuation_aeval_sub_le3 (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem valuation_eval_unit {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ compare_of_coordinate_dependence z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact valuation_aeval_mul_le valuation_eval_lt_one
    (valuation_coord_le_one _ (by rwa [norm_neg]))

theorem valuation_eval_ratio_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, InOpenDiscOrAnnulus c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ compare_of_coordinate_dependence z c η := by
  induction s with
  | nil =>
    have h := valuation_coord_le_one (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact valuation_aeval_le_one10 (valuation_eval_unit a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem coord_vector_norm_le_one {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
    (hb : ‖b‖ ≤ 1) :
    (∀ m, ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff m‖ ≤ 1) ∧
      ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff 0‖ = 1 := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X']
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp
    · simpa using hb
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X', if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp

def evalTriple {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, InOpenDiscOrAnnulus c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ compare_of_coordinate_dependence z c η

theorem evalTriple_valuation_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ compare_of_coordinate_dependence z c η) : evalTriple z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem evalTriple_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    evalTriple z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact evalTriple_valuation_le (valuation_coord_le_one 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact valuation_coord_le_one 1 (by simp)

theorem evalTriple_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : evalTriple z c η x) (hy : evalTriple z c η y) :
    evalTriple z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert valuation_aeval_le_one10 hx hy using 1
  ring

theorem evalTriple_two {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : evalTriple z c η x) (hy : evalTriple z c η y) :
    evalTriple z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := valuation_eval_ratio_le (z := z) (η := η) hs
  have hP' := valuation_eval_ratio_le (z := z) (η := η) hs'
  have hAllMem : ∀ α ∈ s ++ s', InOpenDiscOrAnnulus c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, hAllMem, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert valuation_aeval_mul_le (valuation_aeval_le_one10 (valuation_aeval_le_one10
      (valuation_coord_le_one _ hq) hP) hy) (valuation_aeval_le_one10 hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', hAllMem, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert valuation_aeval_mul_le (valuation_aeval_le_one10 (valuation_aeval_le_one10
      (valuation_coord_le_one _ hq) hP') hx) (valuation_aeval_le_one10 hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem evalTriple_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    evalTriple z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have hNonzero : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hZNe6 : z ≠ 0 := by simpa using hNonzero 0
  by_cases hIn : InOpenDiscOrAnnulus c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (hNonzero β)]
    simpa using valuation_coord_le_one (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := coord_vector_norm_le_one β⁻¹ 0
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb)
    refine ⟨1, 1 - MvPolynomial.C β⁻¹ * MvPolynomial.X 0, fun m => ?_, hu, hu0, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · have hd : 1 - (algebraMap (PadicAlgCl p) F β)⁻¹ * z =
          -(algebraMap (PadicAlgCl p) F β)⁻¹ * (z - algebraMap (PadicAlgCl p) F β) := by
        field_simp; ring
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_inv₀, map_neg, List.map_nil, List.prod_nil, Matrix.cons_val_zero]
      rw [hd]
      field_simp
  · have hlt : ‖β‖ < 1 := lt_of_not_ge hb
    have hc0 : c ≠ 0 := by rintro rfl; exact hIn ⟨hlt, Or.inl rfl⟩
    have hNormLe : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := coord_vector_norm_le_one (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ hNormLe (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [hNonzero β]

theorem evalTriple_mul_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have hNonzero : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hZNe6 : z ≠ 0 := by simpa using hNonzero 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have hCoeffNormLe3 : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
      1 - ∑ m ∈ S1, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, hS1, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    have e : (algebraMap (PadicAlgCl p) F[X]) (Φ.coeff m) *
        (![C z, C w, X] 0 ^ m 0 * ![C z, C w, X] 1 ^ m 1 * ![C z, C w, X] 2 ^ m 2) =
        C (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) * X ^ m 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m 2 = 1
    · rw [if_pos hm.symm, if_pos hm]
    · rw [if_neg (Ne.symm hm), if_neg hm]
  rw [hCoeffNormLe3, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have hPowSplit : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hPowSplit, hw, div_pow, pow_add]
    field_simp
  have hEvalEq : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have hTranscendental19 := (transcendental_iff.mp hE.free) _ hEvalEq
  have hCoeffN := Polynomial.ext_iff.mp hTranscendental19 N
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at hCoeffN
  simp only [Polynomial.coeff_C_mul_X_pow] at hCoeffN
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have hI2EqOne : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with hRewrite12
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have hIndexEq23 : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, hIndexEq23, hI2EqOne]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hE.int i) (pow_nonneg (norm_nonneg _) _)
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← hCoeffN, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem evalTriple_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : IsIntegralAnnulusPresentation z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ compare_of_coordinate_dependence z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, InOpenDiscOrAnnulus c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | evalTriple z c η x}
      mul_mem' := fun ha hb => evalTriple_one ha hb
      add_mem' := fun ha hb => evalTriple_two ha hb
      algebraMap_mem' := fun t => evalTriple_zero t }
  have hzMemS : z ∈ S := evalTriple_valuation_le valuation_eval_lt_one
  have hTranscendental19 : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hzMemS)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hinv : ∀ Q : (PadicAlgCl p)[X], (Polynomial.aeval z Q)⁻¹ ∈ S := by
    intro Q
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X, mul_inv]
    rw [← Multiset.prod_map_inv]
    refine S.mul_mem ?_ (Subalgebra.multiset_prod_mem _ fun y hy => ?_)
    · rw [← map_inv₀]; exact S.algebraMap_mem _
    · obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
      exact evalTriple_aeval hz β
  have hAdjoinSubset : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (hTranscendental19 r) (hinv s)
  have hDegLe127 := Polynomial.le_natDegree_of_ne_zero (evalTriple_mul_relation hE)
  rw [hE.least] at hDegLe127
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos hDegLe127
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => hAdjoinSubset r r.2 }
  have hEtaMemS : η ∈ S' := evalTriple_valuation_le valuation_eval_eq_one
  obtain ⟨C, s, hC, hs, hn⟩ : evalTriple z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hEtaMemS) hx2
  have hNonzero : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((_root_.map_ne_zero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact hNonzero α hα

theorem eval_eq_sum_monomials2 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (q : Fin 3 → R) :
    ∃ (c : R) (S : Fin 3 → MvPolynomial (Fin 3) R),
      A = MvPolynomial.C c + ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ∀ i, (S i).coeff 0 - A.coeff (Finsupp.single i 1) ∈ Ideal.span (Set.range q) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, by simp, fun i => ?_⟩
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add A B hA hB =>
    obtain ⟨c, S, hS, hc⟩ := hA
    obtain ⟨d, T, hT, hd⟩ := hB
    refine ⟨c + d, S + T, ?_, fun i => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add]),
        Finset.sum_add_distrib, map_add]
      conv_lhs => rw [hS, hT]
      ring
    · have h := Ideal.add_mem _ (hc i) (hd i)
      convert h using 1
      simp only [Pi.add_apply, MvPolynomial.coeff_add]
      ring
  | mul_X A j hA =>
    obtain ⟨c, S, hS, hc⟩ := hA
    refine ⟨c * q j, fun i => S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0,
      ?_, fun i => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have e : ∀ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * (S i * MvPolynomial.X j) =
          (MvPolynomial.X i - MvPolynomial.C (q i)) * S i * MvPolynomial.X j :=
        fun i => (mul_assoc _ _ _).symm
      simp only [e, ← Finset.sum_mul]
      conv_lhs => rw [hS]
      rw [map_mul]
      ring
    · by_cases hij : i = j
      · subst hij
        have h0 := congrArg MvPolynomial.constantCoeff hS
        simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X] at h0
        have key : c - A.coeff 0 = ∑ x, q x * MvPolynomial.constantCoeff (S x) := by
          rw [← MvPolynomial.constantCoeff_eq, h0]
          simp only [zero_sub, neg_mul, Finset.sum_neg_distrib]
          ring
        have e : (S i * MvPolynomial.X i + if i = i then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X i).coeff (Finsupp.single i 1) = c - A.coeff 0 := by
          rw [if_pos rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C]
          simp
        rw [e, key]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
      · have e : (S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X j).coeff (Finsupp.single i 1) = 0 := by
          rw [if_neg hij, add_zero, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
          simp [hij]
        rw [e]
        exact zero_mem _

theorem norm_eval_le_of_coeff {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have hMemIffNormLe : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (hMemIffNormLe _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (hMemIffNormLe _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := eval_eq_sum_monomials2 A' q'
  have hMapEq12 := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at hMapEq12
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at hMapEq12
  have hEvalEq85 : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [hMapEq12]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (hMemIffNormLe _).1 ((S' i).coeff m).2
  · rw [hEvalEq85]
    exact hMapEq12
  · have e : (MvPolynomial.map f (S' i)).coeff 0 - A.coeff (Finsupp.single i 1) =
        f ((S' i).coeff 0 - A'.coeff (Finsupp.single i 1)) := by
      rw [map_sub, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, hA']
    rw [e]
    have key : ∀ x ∈ Ideal.span (Set.range q'), ‖f x‖ < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact hlt j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((hMemIffNormLe _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem coeff_add_norm_le {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_finset_sum_le_sup _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem coeff_mul_norm_le {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [MvPolynomial.coeff_add]; exact (norm_add_le_max2 _ _).trans (max_le (hP m) (hQ m))

theorem coeff_sub_norm_le {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (norm_add_le_max2 _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem coeff_C_norm_le_one {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem coeff_X_norm_le_one {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem norm_one_sub_of_norm_lt_one {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max2 _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := norm_add_le_max2 (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem norm_eval_le_sup_coeff {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, hSubstEq5, -⟩ := norm_eval_le_of_coeff P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff hSubstEq5
  simp only [map_add, map_mul, map_sub, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, Fin.sum_univ_three] at h0
  have e : MvPolynomial.eval q P - P.coeff 0 = q 0 * MvPolynomial.constantCoeff (S 0) +
      q 1 * MvPolynomial.constantCoeff (S 1) + q 2 * MvPolynomial.constantCoeff (S 2) := by
    rw [← MvPolynomial.constantCoeff_eq, h0]; ring
  have t : ∀ i, ‖q i * MvPolynomial.constantCoeff (S i)‖ < 1 := fun i => by
    have := hS i 0
    rw [← MvPolynomial.constantCoeff_eq] at this
    rw [norm_mul]
    nlinarith [norm_nonneg (q i), norm_nonneg (MvPolynomial.constantCoeff (S i)), hq i]
  rw [e]
  exact (norm_add_le_max2 _ _).trans_lt
    (max_lt ((norm_add_le_max2 _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem valuation_aeval_integral_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem valuation_shift_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, hSubstEq5, -⟩ := norm_eval_le_of_coeff P q hP hq
  have h := congrArg (MvPolynomial.aeval x) hSubstEq5
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (valuation_aeval_integral_le v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem valuation_aeval_eq_one_of_unit_constant_coeff {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := valuation_shift_le v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := norm_eval_le_sup_coeff P q hP hq
  have hNonzero : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ hNonzero
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem valuation_relation_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c)
    (hF : H.IsAdapted3 η) {n : F} (hn : n ∈ compare_of_coordinate_dependence z c η) {α : PadicAlgCl p} (hα : InOpenDiscOrAnnulus c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ compare_of_coordinate_dependence z c η := by
  classical
  obtain ⟨hcst, hxLe2⟩ := valuation_algebraMap_le_of_norm H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, hValueEq⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hQZero11 : q 0 = α := by rw [hq]; rfl
  have hQOne3 : q 1 = c / α := by rw [hq]; rfl
  have hq2EqT : q 2 = t := by rw [hq]; rfl
  have hEtaEq10 : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
  have hZne : z - algebraMap (PadicAlgCl p) F α ≠ 0 := fun h =>
    hE.free ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by simpa using h⟩
  have hα0 : c ≠ 0 → α ≠ 0 := fun hc0 h => by
    rcases hα.2 with h' | h'
    · exact hc0 h'
    · rw [h, norm_zero] at h'; exact absurd h' (not_lt.mpr (norm_nonneg c))
  obtain ⟨e, he⟩ : ∃ e : PadicAlgCl p, e = if c = 0 then 1 else α := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; split_ifs with hc0
    · exact one_ne_zero
    · exact hα0 hc0
  have hNormELe : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have hNormDivLtOne : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have hCoordNormLt : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [hQZero11]; exact hα.1
    · show ‖q 1‖ < 1; rw [hQOne3]; exact hNormDivLtOne
    · show ‖q 2‖ < 1; rw [hq2EqT]; exact ht
  have hqNormLe : ∀ i, ‖q i‖ ≤ 1 := fun i => (hCoordNormLt i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, hQOne3, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).mpr (hα0 hc0)
      have hZNe6 : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have hDiffValLtOne : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, hQOne3]; subst hc0; simp
    · have hα' := hα0 hc0
      have hValZLeOne : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact hxLe2)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, hValZLeOne, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt hxLe2
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, hQZero11]; exact hxLe2
    · exact hDiffValLtOne
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, hq2EqT]; exact hValueEq
  have hxValLe : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have hRelLt := valuation_aeval_eq_one_of_unit_constant_coeff (H.u α) x q hcst hxValLe hxq hCoordNormLt B hB hB0
  have hEvalNeZero43 : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hRelLt; exact zero_ne_one hRelLt
  rw [Valuation.map_div, hRelLt, div_one] at hu
  have hEvalZero110 : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (valuation_shift_le _ x q hcle hxValLe hxq hqNormLe A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have hEvalEqT : MvPolynomial.eval q Φ = t := by
    have h1 := valuation_shift_le _ x q hcle hxValLe hxq hqNormLe Φ hE.int
    rw [← hEtaEq10] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, hq2EqT] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, hCoeffMem75, -⟩ := norm_eval_le_of_coeff A q hA hqNormLe
  obtain ⟨T, hT, hTSpec, hEvalZero109⟩ := norm_eval_le_of_coeff Φ q hE.int hqNormLe
  have hT2CoeffLt : ‖(T 2).coeff 0‖ < 1 := by
    have h := hEvalZero109 hCoordNormLt 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (norm_add_le_max2 _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) hCoeffMem75
  have hAevalEq := congrArg (MvPolynomial.aeval x) hTSpec
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, hEvalZero110, hEvalEqT, map_zero, zero_add] at eA hAevalEq
  rw [← hEtaEq10] at hAevalEq
  rw [hx0, hQZero11, hx2, hq2EqT] at eA hAevalEq
  have hOneSubCoeffLe : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    coeff_sub_norm_le (coeff_C_norm_le_one (by simp)) (hT 2)
  have hNormConstCoeff : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl]
    exact norm_one_sub_of_norm_lt_one hT2CoeffLt
  have hRelLtAux := valuation_aeval_eq_one_of_unit_constant_coeff (H.u α) x q hcst hxValLe hxq hCoordNormLt _ hOneSubCoeffLe hNormConstCoeff
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hRelLtAux; exact zero_ne_one hRelLtAux
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, coeff_add_norm_le hB hOneSubCoeffLe, ?_, ?_⟩
  · exact coeff_mul_norm_le
      (coeff_add_norm_le hOneSubCoeffLe (coeff_sub_norm_le (coeff_add_norm_le (coeff_C_norm_le_one hNormELe)
        (hS 0)) (coeff_add_norm_le (coeff_X_norm_le_one 1) (hS 1))))
      (coeff_add_norm_le (hS 2) (coeff_sub_norm_le (coeff_add_norm_le (coeff_C_norm_le_one hNormELe)
        (hT 0)) (coeff_add_norm_le (coeff_X_norm_le_one 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, hNormConstCoeff, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero hEvalNeZero43 hZne) (mul_ne_zero hEvalNeZero43 hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * hAevalEq +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem pow_mul_mem_ideal_pow {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
    (N : ℕ) (hy : y ∈ I ^ N) (h : (1 - Q) * d = y) : d ∈ I ^ N := by
  have key : ∀ k, k ≤ N → d ∈ I ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd : d = y + Q * d := by rw [← h]; ring
      rw [hd]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hk hy) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hQ (ih (by omega))
  exact key N le_rfl

theorem mem_of_forall_ideal_pow {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (c x : R) (h : ∀ N : ℕ, x ∈ Ideal.span {c} ⊔ I ^ N) :
    ∃ r ∈ I, (1 - r) * x ∈ Ideal.span {c} := by
  set J := Ideal.span {c}
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h i)
    have hx : (Ideal.Quotient.mk J x : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hx]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).mp hmem
  refine ⟨r, r.2, ?_⟩
  have h2 : Ideal.Quotient.mk J ((r : R) * x) = Ideal.Quotient.mk J x := by
    rw [map_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hr
    exact hr
  have h3 := Ideal.Quotient.eq.mp h2
  have e : (1 - (r : R)) * x = -((r : R) * x - x) := by ring
  rw [e]
  exact J.neg_mem h3

namespace approx_log_extension

def integerRingOf {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem integerRing_noetherian {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : PadicAlgCl p} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hn : (minpoly ℚ_[p] x).natDegree ≤ finrank ℚ_[p] L := by
    have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : L)
    rwa [IntermediateField.minpoly_eq] at h
  have hpos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hn
  have hNormPowDeg : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, hNormPowDeg, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem exists_mem_integer_ring_eq_mul_of_norm_le {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ integerRingOf L) (hy : y ∈ integerRingOf L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ integerRingOf L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem integerRing_norm_lt_one_ideal {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (integerRingOf L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : integerRingOf L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := integerRing_noetherian L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := integerRing_noetherian L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have hFindMin := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := exists_mem_integer_ring_eq_mul_of_norm_le L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem exists_noetherian_subring_containing {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := integerRing_norm_lt_one_ideal (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨integerRingOf (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => exists_mem_integer_ring_eq_mul_of_norm_le _ hx hy h0 hxy⟩

theorem valuation_finset_sum_le_max {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) {ι : Type*} (s : Finset ι) (a b : ι → A) (ha : ∀ i, v (a i) ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) < 1) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : v (∏ i ∈ s, b i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one fun i _ => hb i
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha j)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB) (hab j)

theorem valuation_aeval_le_of_coeff {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine valuation_finset_sum_le_max v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i => by rw [map_pow]; exact pow_le_one' (hy i) _) fun i => ?_
  show v (x i ^ d i - y i ^ d i) < 1
  induction d i with
  | zero => simp
  | succ n ih =>
    have e : x i ^ (n + 1) - y i ^ (n + 1) = x i ^ n * (x i - y i) + (x i ^ n - y i ^ n) * y i :=
      by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' (hx i) _)) (hxy i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i)) ih

theorem norm_natCast_le_one4 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (norm_add_le_max2 _ _).trans (max_le ih (by simp))

theorem integral_eval_norm_le_one {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) (x : Fin 3 → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ < 1) : ‖MvPolynomial.eval x P‖ < 1 := by
  classical
  rw [MvPolynomial.eval_eq']
  have term : ∀ d, ‖P.coeff d * ∏ i, x i ^ d i‖ < 1 := by
    intro d
    rw [norm_mul, norm_prod]
    by_cases hd : d = 0
    · subst hd; simpa using h0
    · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h; exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      have hProdNormLt : ∏ i, ‖x i ^ d i‖ < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ‖x j ^ d j‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hx j) hj
        have h2 : ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i).le
        calc ‖x j ^ d j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ ‖x j ^ d j‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h1
      calc ‖P.coeff d‖ * ∏ i, ‖x i ^ d i‖ ≤ 1 * ∏ i, ‖x i ^ d i‖ :=
            mul_le_mul_of_nonneg_right (hP d) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hProdNormLt
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have hNonzero : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' hNonzero fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have hCLtOne : C < 1 := (Finset.sup'_lt_iff hNonzero).mpr fun d _ => term d
    have hCNonneg : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hNonzero.choose_spec)
    exact lt_of_le_of_lt (norm_finset_sum_le_sup _ _ C hCNonneg fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) hCLtOne

theorem valuation_mvEval_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z (0 : PadicAlgCl p) η Φ)
    (H : Hypotheses2 D z 0) (hF : H.IsAdapted3 η) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t ∧
      ‖1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  have hIn : InOpenDiscOrAnnulus (0 : PadicAlgCl p) 0 := ⟨by simp, Or.inl rfl⟩
  obtain ⟨t, ht, hη⟩ := hF.value 0 hIn
  obtain ⟨hc, hz⟩ := valuation_algebraMap_le_of_norm H hIn
  rw [map_zero, sub_zero] at hz
  have hc1 : ∀ s : PadicAlgCl p, H.u 0 (ι s) ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · rw [hs, map_zero, Valuation.map_zero]; exact zero_le
    · exact (hc s hs).le
  have hEtaValLe : H.u 0 η ≤ 1 := by
    have e : η = (η - ι t) + ι t := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hη.le (hc1 t))
  have hEtaEq10 : η = MvPolynomial.eval₂ ι ![z, 0, η] Φ := by
    have := hE.root
    rw [map_zero, zero_div, MvPolynomial.aeval_def] at this
    exact this
  have hValBound34 : ι (MvPolynomial.eval ![0, 0, t] Φ) =
      MvPolynomial.eval₂ ι (ι ∘ ![0, 0, t]) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hdiff : H.u 0 (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) < 1 := by
    rw [hValBound34]
    conv_lhs => rw [hEtaEq10]
    refine valuation_aeval_le_of_coeff (H.u 0) ι Φ (fun m => hc1 _) _ _ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact hz.le
      · simp
      · exact hEtaValLe
    · intro i; exact hc1 _
    · intro i; fin_cases i
      · simpa using hz
      · simp
      · simpa using hη
  have hfix : MvPolynomial.eval ![0, 0, t] Φ = t := by
    by_contra hNonzero
    have hne' : t - MvPolynomial.eval ![0, 0, t] Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hNonzero)
    have h1 := hc _ hne'
    have e : ι (t - MvPolynomial.eval ![0, 0, t] Φ) =
        (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) - (η - ι t) := by
      rw [map_sub]; ring
    rw [e] at h1
    have h2 := Valuation.map_sub (H.u 0) (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) (η - ι t)
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 (max_lt hdiff hη)) (lt_irrefl 1)
  refine ⟨t, ht, hfix, ?_⟩
  have hDerivNormLt : ‖MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    refine integral_eval_norm_le_one _ (fun m => ?_) ?_ _ ?_
    · rw [MvPolynomial.coeff_pderiv, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hE.int _) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact_mod_cast norm_natCast_le_one4 _
    · rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    · intro i; fin_cases i <;> simp [ht]
  set e := MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)
  apply le_antisymm
  · have := norm_add_le_max2 (1 : PadicAlgCl p) (-e)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hDerivNormLt.le)
  · have := norm_add_le_max2 (1 - e) e
    rw [sub_add_cancel, norm_one] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (this.trans_lt (max_lt hlt hDerivNormLt)) (lt_irrefl 1)

theorem eval_map_ringHom {R B : Type} [CommRing R] [CommRing B] (ι : R →+* B)
    (a b : B) (P : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] P) =
      MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, derivative_mul, ih, Derivation.leibniz,
      MvPolynomial.pderiv_X]
    fin_cases i <;> simp <;> ring

theorem eval_polynomial_subst {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (E : R[X]) :
    eval E (MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P) =
      MvPolynomial.eval₂ C ![X, 0, E] P := by
  rw [← coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

theorem eval_subst_root_eq {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {E : R[X]} {t : R} (hE : E.coeff 0 = t) :
    (MvPolynomial.eval₂ C ![X, 0, E] P).coeff 0 = MvPolynomial.eval ![0, 0, t] P := by
  rw [← constantCoeff_apply, MvPolynomial.hom_eval₂]
  have h1 : (constantCoeff : R[X] →+* R).comp C = RingHom.id R := by
    ext r
    simp
  have h2 : (fun i => constantCoeff (![X, 0, E] i)) = ![(0 : R), 0, t] := by
    funext i
    fin_cases i <;> simp [hE]
  rw [h1, h2]
  rfl

theorem eval_zero_of_relation {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {t w : R} (h0 : MvPolynomial.eval ![0, 0, t] P = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 P)) = 1) :
    ∃ E : ℕ → R[X], ∀ N, (E N).coeff 0 = t ∧
      X ^ (N + 1) ∣ MvPolynomial.eval₂ C ![X, 0, E N] P - E N ∧
      X ^ (N + 1) ∣ E (N + 1) - E N := by
  set G : R[X] → R[X] := fun E => MvPolynomial.eval₂ C ![X, 0, E] P - E with hG
  set Ψ : R[X][X] := MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P with hΨ
  have hg : ∀ E, (Ψ - X).eval E = G E := by
    intro E
    rw [eval_sub, eval_X, hΨ, eval_polynomial_subst]
  have hd : ∀ E, (derivative (Ψ - X)).eval E =
      MvPolynomial.eval₂ C ![X, 0, E] (MvPolynomial.pderiv 2 P) - 1 := by
    intro E
    rw [derivative_sub, derivative_X, hΨ, eval_map_ringHom, eval_sub, eval_one,
      eval_polynomial_subst]
  let E : ℕ → R[X] := fun N => Nat.rec (C t) (fun _ e => e + C w * G e) N
  have hEZero7 : E 0 = C t := rfl
  have hERec : ∀ N, E (N + 1) = E N + C w * G (E N) := fun _ => rfl
  have key : ∀ N, (E N).coeff 0 = t ∧ X ^ (N + 1) ∣ G (E N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [hEZero7], ?_⟩
      rw [zero_add, pow_one, X_dvd_iff, hEZero7, hG]
      simp only
      rw [coeff_sub, eval_subst_root_eq P (coeff_C_zero), h0, coeff_C_zero, sub_self]
    | succ N ih =>
      obtain ⟨hc, hXPowDvd⟩ := ih
      have hX : X ∣ G (E N) := (dvd_pow_self X (Nat.succ_ne_zero N)).trans hXPowDvd
      have hCoeffZero : (G (E N)).coeff 0 = 0 := X_dvd_iff.mp hX
      refine ⟨?_, ?_⟩
      · rw [hERec, coeff_add, coeff_C_mul, hCoeffZero, mul_zero, add_zero, hc]
      · obtain ⟨Q, hQ⟩ := hXPowDvd
        have hL : X ∣ 1 + (derivative (Ψ - X)).eval (E N) * C w := by
          rw [X_dvd_iff, hd, coeff_add, coeff_one_zero, mul_comm, coeff_C_mul, coeff_sub,
            coeff_one_zero, eval_subst_root_eq (MvPolynomial.pderiv 2 P) hc]
          linear_combination -hu
        obtain ⟨L, hL⟩ := hL
        obtain ⟨k, hk⟩ := binomExpansion (Ψ - X) (E N) (C w * G (E N))
        rw [hg, hg, ← hERec] at hk
        rw [hk, hQ]
        exact ⟨Q * L + k * C w ^ 2 * X ^ N * Q ^ 2, by linear_combination (X ^ (N + 1) * Q) * hL⟩
  refine ⟨E, fun N => ⟨(key N).1, (key N).2, ?_⟩⟩
  rw [hERec, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (key N).2 _

theorem subring_coeffs_eval_mem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (E : O[X]) :
    MvPolynomial.aeval ![X, 0, E.map O.subtype] (MvPolynomial.map O.subtype P) =
      (MvPolynomial.eval₂ C ![X, 0, E] P).map O.subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun x => by simp
  · funext i
    fin_cases i <;> simp

theorem subring_coeffs_mul_mem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (x : O) :
    MvPolynomial.eval ![0, 0, (x : PadicAlgCl p)] (MvPolynomial.map O.subtype P) =
      O.subtype (MvPolynomial.eval ![0, 0, x] P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> simp


theorem subring_coeffs_comp_mem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O) {t w : PadicAlgCl p}
    (ht : t ∈ O) (hw : w ∈ O) (h0 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) = 1) :
    ∃ e : ℕ → (PadicAlgCl p)[X], (∀ N n, (e N).coeff n ∈ O) ∧ (∀ N, (e N).coeff 0 = t) ∧
      (∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧
        MvPolynomial.aeval ![X, 0, e N] Φ - e N = X ^ N * q) ∧
      ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧ e (N + 1) - e N = X ^ N * q := by
  have hlift : Φ ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hΦ m⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hlift
  have hEvalP : MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)] P = ⟨t, ht⟩ :=
    Subtype.ext ((subring_coeffs_mul_mem O P ⟨t, ht⟩).symm.trans h0)
  have hu' : (⟨w, hw⟩ : O) * (1 - MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)]
      (MvPolynomial.pderiv 2 P)) = 1 := by
    rw [MvPolynomial.pderiv_map] at hu
    have h := subring_coeffs_mul_mem O (MvPolynomial.pderiv 2 P) ⟨t, ht⟩
    apply Subtype.ext
    push_cast
    rw [h] at hu
    exact hu
  obtain ⟨E, hE⟩ := eval_zero_of_relation P hEvalP hu'
  have hc : ∀ (f : O[X]) n, (f.map O.subtype).coeff n ∈ O := fun f n => by
    rw [coeff_map]
    exact SetLike.coe_mem _
  refine ⟨fun N => (E N).map O.subtype, fun N n => hc _ n, fun N => ?_, fun N => ?_,
    fun N => ?_⟩
  · rw [coeff_map, (hE N).1]
    rfl
  · obtain ⟨Q, hQ⟩ := (hE N).2.1
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [subring_coeffs_eval_mem, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, map_X, pow_succ, mul_assoc]
  · obtain ⟨Q, hQ⟩ := (hE N).2.2
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [← Polynomial.map_sub, hQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      map_X, pow_succ, mul_assoc]

theorem valuation_eval_integral_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (w : Valuation F Γ) (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (hSmallNorm4 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O)
    (hUnitBall2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {z η : F} (hz : w z < 1) (hη : w η < 1)
    (hEtaEq10 : η = MvPolynomial.aeval ![z, 0, η] Φ) (N : ℕ) (e q : (PadicAlgCl p)[X])
    (he : ∀ n, e.coeff n ∈ O) (he0 : ‖e.coeff 0‖ < 1) (hq : ∀ n, q.coeff n ∈ O)
    (hf : MvPolynomial.aeval ![X, 0, e] Φ - e = X ^ N * q) :
    ∃ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, Q.coeff m ∈ O) ∧
      w (MvPolynomial.aeval ![z, 0, η] Q) < 1 ∧
      (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - aeval z e) = z ^ N * aeval z q ∧
      w (η - aeval z e) ≤ w z ^ N := by
  classical
  set K := PadicAlgCl p
  set S : MvPolynomial (Fin 3) K := Polynomial.aeval (MvPolynomial.X 0) e with hSDef16
  set Q : MvPolynomial (Fin 3) K := ∑ m ∈ Φ.support, MvPolynomial.C (Φ.coeff m) *
    MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
    ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * S ^ (m 2 - 1 - i) with hQDef
  set E : F := aeval z e with hEEq
  set T : Subring (MvPolynomial (Fin 3) K) := (MvPolynomial.map O.subtype).range
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ T :=
    fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hC : ∀ c ∈ O, (MvPolynomial.C c : MvPolynomial (Fin 3) K) ∈ T :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hS : S ∈ T := by
    rw [hSDef16, aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact T.mul_mem (hC _ (he i)) (T.pow_mem (hX 0) _)
  have hQMemT : Q ∈ T := by
    refine T.sum_mem fun m _ => ?_
    refine T.mul_mem (T.mul_mem (T.mul_mem (hC _ (hΦ m)) (T.pow_mem (hX 0) _))
      (T.pow_mem (hX 1) _)) (T.sum_mem fun i _ => ?_)
    exact T.mul_mem (T.pow_mem (hX 2) _) (T.pow_mem hS _)
  have hAevalS : MvPolynomial.aeval ![z, 0, η] S = E := by
    rw [hSDef16, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have hAevalQ : MvPolynomial.aeval ![z, 0, η] Q = ∑ m ∈ Φ.support, algebraMap K F (Φ.coeff m) *
      z ^ m 0 * 0 ^ m 1 * ∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i) := by
    simp only [hQDef, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hAevalS]
    rfl
  have hAevalExpand : ∀ a : Fin 3 → F, MvPolynomial.aeval a Φ = ∑ m ∈ Φ.support,
      algebraMap K F (Φ.coeff m) * (a 0 ^ m 0 * a 1 ^ m 1 * a 2 ^ m 2) := by
    intro a
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_three]
    rfl
  have hdiff : MvPolynomial.aeval ![z, 0, η] Q * (η - E) =
      MvPolynomial.aeval ![z, 0, η] Φ - MvPolynomial.aeval ![z, 0, E] Φ := by
    rw [hAevalQ, hAevalExpand, hAevalExpand, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, geom_sum₂_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hfv : MvPolynomial.aeval ![z, 0, E] Φ - E = z ^ N * aeval z q := by
    have h := congrArg (Polynomial.aeval z) hf
    rw [map_sub, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_mul, map_pow, aeval_X] at h
    have hSubstFun : (fun i => (Polynomial.aeval z) (![X, 0, e] i)) = ![z, 0, E] := by
      funext i
      fin_cases i <;> simp [hEEq]
    rw [hSubstFun] at h
    exact h
  have hMainIdentity : (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - E) = z ^ N * aeval z q := by
    linear_combination hEtaEq10 - hdiff + hfv
  have hlt : ∀ a b : Γ, a ≤ 1 → b < 1 → a * b < 1 :=
    fun a b ha hb => (mul_le_of_le_one_left' ha).trans_lt hb
  have hlt' : ∀ a b : Γ, a < 1 → b ≤ 1 → a * b < 1 :=
    fun a b ha hb => by rw [mul_comm]; exact hlt b a hb ha
  have hc : ∀ m, w (algebraMap K F (Φ.coeff m)) ≤ 1 := fun m => hw1 _ (hO _ (hΦ m))
  have hE : w E < 1 := by
    rw [hEEq, aeval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    rcases i with _ | i
    · rw [pow_zero, mul_one]
      exact hSmallNorm4 _ he0
    · exact hlt _ _ (hw1 _ (hO _ (he _))) (pow_lt_one' hz (Nat.succ_ne_zero _))
  have hqv : w (aeval z q) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    exact mul_le_one' (hw1 _ (hO _ (hq _))) (pow_le_one' hz.le _)
  have hValQLt : w (MvPolynomial.aeval ![z, 0, η] Q) < 1 := by
    rw [hAevalQ]
    refine w.map_sum_lt one_ne_zero fun m _ => ?_
    have hsum : w (∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i)) ≤ 1 := by
      refine w.map_sum_le fun i _ => ?_
      rw [w.map_mul, w.map_pow, w.map_pow]
      exact mul_le_one' (pow_le_one' hη.le _) (pow_le_one' hE.le _)
    by_cases h1 : m 1 = 0
    · by_cases h0 : m 0 = 0
      · rw [h0, h1]
        simp only [pow_zero, mul_one]
        by_cases h2 : m 2 = 1
        · have hm : m = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, h2]
          rw [h2, hm]
          simpa using hSmallNorm4 _ hUnitBall2
        · rw [w.map_mul]
          refine hlt _ _ (hc m) (w.map_sum_lt one_ne_zero fun i hi => ?_)
          rw [Finset.mem_range] at hi
          rw [w.map_mul, w.map_pow, w.map_pow]
          rcases i with _ | i
          · rw [pow_zero, one_mul]
            exact pow_lt_one' hE (by omega)
          · exact hlt' _ _ (pow_lt_one' hη (Nat.succ_ne_zero _)) (pow_le_one' hE.le _)
      · rw [h1, pow_zero, mul_one, w.map_mul, w.map_mul, w.map_pow]
        exact hlt' _ _ (hlt _ _ (hc m) (pow_lt_one' hz h0)) hsum
    · rw [zero_pow h1]
      simp
  have hOneSubVal : w (1 - MvPolynomial.aeval ![z, 0, η] Q) = 1 := w.map_one_sub_of_lt hValQLt
  refine ⟨Q, ?_, hValQLt, hMainIdentity, ?_⟩
  · obtain ⟨Q', hQ'⟩ := hQMemT
    intro m
    rw [← hQ', MvPolynomial.coeff_map]
    exact (Q'.coeff m).2
  · have h := congrArg w hMainIdentity
    rw [w.map_mul, hOneSubVal, one_mul, w.map_mul, w.map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' hqv

theorem exists_limit_of_approx_seq {p : ℕ} [Fact p.Prime] (e : ℕ → (PadicAlgCl p)[X])
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], e (N + 1) - e N = X ^ N * q) (N M : ℕ) (hM : N ≤ M) :
    X ^ N ∣ e M - e N := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    obtain ⟨q, hq⟩ := hs M
    have h1 : X ^ N ∣ e (M + 1) - e M := by
      rw [hq]
      exact Dvd.dvd.mul_right (pow_dvd_pow X hNM) q
    have e2 : e (M + 1) - e N = (e (M + 1) - e M) + (e M - e N) := by ring
    rw [e2]
    exact dvd_add h1 ih

theorem eval_sub_eval_dvd {p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (a b : (PadicAlgCl p)[X]) (N : ℕ)
    (h : X ^ N ∣ a - b) (n : ℕ) (hn : n < N) :
    (MvPolynomial.aeval ![X, 0, a] A).coeff n = (MvPolynomial.aeval ![X, 0, b] A).coeff n := by
  have hab : Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) a =
      Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) b := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  have hSubstFun : (fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
      (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, a] i)) =
      fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
        (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, b] i) := by
    funext i
    fin_cases i <;> simp [hab]
  have h2 := MvPolynomial.comp_aeval_apply ![X, 0, a]
    (Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N})) A
  rw [hSubstFun, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  have h3 := Polynomial.X_pow_dvd_iff.mp h2 n hn
  rw [Polynomial.coeff_sub, sub_eq_zero] at h3
  exact h3

theorem valuation_series_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, v (algebraMap (PadicAlgCl p) F (A.coeff m)) ≤ 1) (x y : Fin 3 → F) (c : Γ)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ c := by
  let S : Submonoid (F × F) :=
    { carrier := {q | v q.1 ≤ 1 ∧ v q.2 ≤ 1 ∧ v (q.1 - q.2) ≤ c}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨ha, ha', haRel⟩ ⟨hb, hb', hbRel⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [Prod.fst_mul, map_mul]
          exact mul_le_one' ha hb
        · simp only [Prod.snd_mul, map_mul]
          exact mul_le_one' ha' hb'
        · simp only [Prod.fst_mul, Prod.snd_mul]
          have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            calc v a * v (b - b') ≤ 1 * c := mul_le_mul' ha hbRel
              _ = c := one_mul c
          · rw [map_mul]
            calc v (a - a') * v b' ≤ c * 1 := mul_le_mul' haRel hb'
              _ = c := mul_one c }
  have hmono : ∀ d : Fin 3 →₀ ℕ, (∏ i, (x i, y i) ^ d i) ∈ S := fun d =>
    Submonoid.prod_mem S fun i _ => Submonoid.pow_mem S ⟨hx i, hy i, hxy i⟩ _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun d _ => ?_
  have h3 := (hmono d).2.2
  have e1 : (∏ i, (x i, y i) ^ d i).1 = ∏ i, x i ^ d i := by simp [Prod.fst_prod]
  have e2 : (∏ i, (x i, y i) ^ d i).2 = ∏ i, y i ^ d i := by simp [Prod.snd_prod]
  rw [e1, e2] at h3
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * c := mul_le_mul' (hA d) h3
    _ = c := one_mul c

theorem valuation_series_step {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (s t : PadicAlgCl p) :
    v (algebraMap _ F s) ≤ v (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  rw [valuation_algebra_map_eq_mk2 v hr hn hs, valuation_algebra_map_eq_mk2 v hr hn ht, mk_le_mk_iff5]
  have hs' := norm_pos_iff.mpr hs
  have ht' := norm_pos_iff.mpr ht
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact ((Real.log_lt_log_iff hs' ht').mp h).le
    · exact (Real.log_le_log_iff hs' ht').mp h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.log_lt_log hs' h)
    · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem valuation_series_limit {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : Hypotheses2 D z 0) (hF : H.IsAdapted3 η) (e : ℕ → (PadicAlgCl p)[X])
    (he : ∀ N n, ‖(e N).coeff n‖ ≤ 1)
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, ‖q.coeff n‖ ≤ 1) ∧ e (N + 1) - e N = X ^ N * q)
    (hApproxBound13 : ∀ N (ρ : PadicAlgCl p), AdmissibleRadius 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) {C : PadicAlgCl p}
    (hC : C ≠ 0) (hWitness : ∀ ρ : PadicAlgCl p, AdmissibleRadius 0 0 ρ →
      H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C))
    (N n : ℕ) (hn : n < N) :
    ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ := by
  have hs' : ∀ K, ∃ q : (PadicAlgCl p)[X], e (K + 1) - e K = X ^ K * q :=
    fun K => (hs K).imp fun q hq => hq.2
  set f : ℕ → (PadicAlgCl p)[X] := fun M => MvPolynomial.aeval ![X, 0, e M] A with hF4
  show ‖(f N).coeff n‖ ≤ ‖C‖
  have hCNormPos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ‖(f N).coeff n‖ * ‖ρ‖ ^ n ≤ ‖C‖ := by
    intro ρ hRhoNe12 hRhoNormLt
    have hEvalZero110 : AdmissibleRadius 0 0 ρ := ⟨Or.inr rfl, hRhoNe12, hRhoNormLt, by simpa using norm_pos_iff.mpr hRhoNe12⟩
    obtain ⟨M0, hPowLt⟩ := exists_pow_lt_of_lt_one hCNormPos hRhoNormLt
    have hRhoPowLe : ‖ρ‖ ^ (max N M0) ≤ ‖C‖ :=
      (pow_le_pow_of_le_one (norm_nonneg _) hRhoNormLt.le (le_max_right _ _)).trans hPowLt.le
    have hr := H.real 0 ρ
    have hnm := H.norm 0 ρ
    have hcmp := valuation_series_step (H.v 0 ρ) hr hnm
    have hUnitBall2 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1 := fun t ht => by
      have h1 := (hcmp t 1).mpr (by simpa using ht)
      simpa using h1
    have hz : H.v 0 ρ z = H.v 0 ρ (algebraMap _ F ρ) := by
      have h1 := valuation_aeval_le_one5 H hEvalZero110 X
      rw [aeval_X] at h1
      rw [h1, valuation_algebra_map_eq_mk2 (H.v 0 ρ) hr hnm hRhoNe12]
      simp [centeredWeightedPolynomialValue, ex]
    have hValZLeOne : H.v 0 ρ z ≤ 1 := by
      rw [hz]
      exact hUnitBall2 ρ hRhoNormLt.le
    have hTranscendental19 : ∀ P : (PadicAlgCl p)[X], (∀ k, ‖P.coeff k‖ ≤ 1) → H.v 0 ρ (aeval z P) ≤ 1 := by
      intro P hP
      rw [aeval_eq_sum_range]
      refine (H.v 0 ρ).map_sum_le fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact mul_le_one' (hUnitBall2 _ (hP k)) (pow_le_one' hValZLeOne _)
    have hEvalVector : (fun i => aeval z (![X, 0, e (max N M0)] i)) =
        ![z, 0, aeval z (e (max N M0))] := by
      funext i
      fin_cases i <;> simp
    have hfM : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, aeval z (e (max N M0))] A := by
      show aeval z (MvPolynomial.aeval ![X, 0, e (max N M0)] A) = _
      rw [MvPolynomial.comp_aeval_apply, hEvalVector]
    have hdiff : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) ≤
        H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0))) := by
      rw [hfM, map_pow, map_pow, ← hz]
      refine (valuation_series_bound (H.v 0 ρ) A (fun m => hUnitBall2 _ (hA m)) _ _ _ ?_ ?_ ?_).trans
        (hApproxBound13 (max N M0) ρ hEvalZero110)
      · intro i
        fin_cases i
        · simpa using hValZLeOne
        · simp
        · simpa using (hF.small 0 ρ hEvalZero110).le
      · intro i
        fin_cases i
        · simpa using hValZLeOne
        · simp
        · simpa using hTranscendental19 (e (max N M0)) (he (max N M0))
      · intro i
        fin_cases i <;> simp
    have hEvalValLeMax : H.v 0 ρ (aeval z (f (max N M0))) ≤
        max (H.v 0 ρ (algebraMap _ F C)) (H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0)))) := by
      have e' : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, η] A -
          (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) := by ring
      rw [e']
      exact ((H.v 0 ρ).map_sub _ _).trans (max_le_max (hWitness ρ hEvalZero110) hdiff)
    by_cases ha : (f N).coeff n = 0
    · rw [ha, norm_zero, zero_mul]
      exact hCNormPos.le
    have haM : (f (max N M0)).coeff n = (f N).coeff n :=
      eval_sub_eval_dvd A (e (max N M0)) (e N) N
        (exists_limit_of_approx_seq e hs' N (max N M0) (le_max_left _ _)) n hn
    have hex : ex 0 (f (max N M0)) = f (max N M0) := by simp [ex]
    have hle := gaussValuation_mul (0 : PadicAlgCl p) (Real.log ‖ρ‖) 0 (f (max N M0)) n
      (by rw [hex, haM]; exact ha)
    rw [hex, haM, ← valuation_aeval_le_one5 H hEvalZero110] at hle
    have hValBound34 : H.v 0 ρ (algebraMap _ F ((f N).coeff n * ρ ^ n)) =
        mk (Real.log ‖(f N).coeff n‖ + (n : ℝ) * Real.log ‖ρ‖) ((0 : ℤ) * (n : ℤ)) := by
      rw [valuation_algebra_map_eq_mk2 (H.v 0 ρ) hr hnm (mul_ne_zero ha (pow_ne_zero _ hRhoNe12)), norm_mul, norm_pow,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr hRhoNe12)),
        Real.log_pow, zero_mul]
    rw [← hValBound34] at hle
    rcases le_max_iff.mp (hle.trans hEvalValLeMax) with h | h
    · rw [← norm_pow, ← norm_mul]
      exact (hcmp _ _).mp h
    · rw [← norm_pow, ← norm_mul]
      exact ((hcmp _ _).mp h).trans (by rw [norm_pow]; exact hRhoPowLe)
  refine not_lt.mp fun hlt => ?_
  obtain ⟨q, hQZero11, hQOne3⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr1 : 1 < ‖(f N).coeff n‖ / ‖C‖ := (one_lt_div hCNormPos).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((‖q‖ ^ n)⁻¹) hr1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq q (Nat.succ_pos k)
  have hRhoPowEq : ‖ρ‖ ^ (k + 1) = ‖q‖ := by rw [← norm_pow, hρ]
  have hRhoNe12 : ρ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (Nat.succ_ne_zero k)] at hRhoPowEq
    rw [← hRhoPowEq] at hQZero11
    exact lt_irrefl _ hQZero11
  have hRhoNormLt : ‖ρ‖ < 1 := by
    refine not_le.mp fun h1 => ?_
    have := one_le_pow₀ (n := k + 1) h1
    rw [hRhoPowEq] at this
    exact absurd hQOne3 (not_lt.mpr this)
  have hCoeffPowLe : ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n ≤ ‖C‖ ^ (k + 1) := by
    calc ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n = (‖(f N).coeff n‖ * ‖ρ‖ ^ n) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, hRhoPowEq]
      _ ≤ ‖C‖ ^ (k + 1) := pow_le_pow_left₀ (by positivity) (key ρ hRhoNe12 hRhoNormLt) (k + 1)
  have hCoordNormLt : 0 < ‖q‖ ^ n := pow_pos hQZero11 n
  have h1 : (‖q‖ ^ n)⁻¹ < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) :=
    hk.trans_le (pow_le_pow_right₀ hr1.le (Nat.le_succ k))
  have h2 : 1 < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n := by
    calc (1 : ℝ) = (‖q‖ ^ n)⁻¹ * ‖q‖ ^ n := (inv_mul_cancel₀ hCoordNormLt.ne').symm
      _ < _ := mul_lt_mul_of_pos_right h1 hCoordNormLt
  have h3 : (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos hCNormPos _)]
    exact hCoeffPowLe
  exact absurd h2 (not_lt.mpr h3)

theorem subring_coeffs_of_map {K : Type} [CommRing K] (O : Subring K)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, hA m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum A]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem polynomial_eval_mem_subring {K : Type} [CommRing K] (O : Subring K) (e : K[X])
    (he : ∀ n, e.coeff n ∈ O) : ∃ e' : O[X], Polynomial.map O.subtype e' = e :=
  (Polynomial.mem_lifts e).1 ((Polynomial.lifts_iff_coeff_lifts e).2 fun n => ⟨⟨_, he n⟩, rfl⟩)

theorem mvPoly_comp_eval {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (E : MvPolynomial (Fin 3) R) :
    ∃ G : MvPolynomial (Fin 3) R,
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A -
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A = (MvPolynomial.X 2 - E) * G := by
  have h : ∀ v : Fin 3 → MvPolynomial (Fin 3) R,
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.aeval v A) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
          (v i)) A := fun v => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have h2 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.X 2) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) E := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have h3 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A) := by
    rw [h, h]
    refine congrArg (fun v => MvPolynomial.aeval v A) ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h3
  exact h3

theorem eval_map_comp_ringHom2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 3 → S) (v : Fin 3 → MvPolynomial (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval₂Hom φ w (MvPolynomial.aeval v P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂Hom φ w (v i)) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]

theorem valuation_remainder_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O)
    (e : (PadicAlgCl p)[X]) (he : ∀ n, e.coeff n ∈ O) (z η : F) :
    (∀ n, (MvPolynomial.aeval ![X, 0, e] A).coeff n ∈ O) ∧
      ∃ G : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, G.coeff m ∈ O) ∧
        MvPolynomial.aeval ![z, 0, η] A = aeval z (MvPolynomial.aeval ![X, 0, e] A) +
          (η - aeval z e) * MvPolynomial.aeval ![z, 0, η] G := by
  obtain ⟨A', rfl⟩ := subring_coeffs_of_map O A hA
  obtain ⟨e', rfl⟩ := polynomial_eval_mem_subring O e he
  have h1 : MvPolynomial.aeval ![X, 0, Polynomial.map O.subtype e'] (MvPolynomial.map O.subtype A')
      = Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp
    · funext i
      fin_cases i <;> simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  set φ : O →+* F := (algebraMap (PadicAlgCl p) F).comp O.subtype with hφ
  obtain ⟨G', hG'⟩ := mvPoly_comp_eval A'
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e')
  refine ⟨MvPolynomial.map O.subtype G', fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  have hC : (MvPolynomial.eval₂Hom φ ![z, 0, η]).comp MvPolynomial.C = φ :=
    RingHom.ext fun x => by simp
  have hMapEq12 : ∀ P : MvPolynomial (Fin 3) O, MvPolynomial.aeval ![z, 0, η]
      (MvPolynomial.map O.subtype P) = MvPolynomial.eval₂ φ ![z, 0, η] P := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have hAevalMap : aeval z (Polynomial.map O.subtype e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hE : MvPolynomial.eval₂Hom φ ![z, 0, η]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.hom_eval₂, hC]
    simp
  have hEvalEq85 := congrArg (MvPolynomial.eval₂Hom φ ![z, 0, η]) hG'
  rw [map_sub, map_mul, map_sub, eval_map_comp_ringHom2, eval_map_comp_ringHom2, hE] at hEvalEq85
  have hAevalMapA : aeval z (Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A')) =
      MvPolynomial.eval₂ φ ![z, 0, Polynomial.eval₂ φ z e'] A' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.coe_eval₂RingHom,
      MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp [hφ]
    · funext i
      fin_cases i <;> simp
  have hEvalFun2 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, MvPolynomial.X 2] i)) = ![z, 0, η] := by
    funext i
    fin_cases i <;> simp
  have hEvalFun : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e'] i)) =
      ![z, 0, Polynomial.eval₂ φ z e'] := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact hE
  rw [hEvalFun2, hEvalFun, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom] at hEvalEq85
  rw [h1, hMapEq12, hMapEq12, hAevalMapA, hAevalMap]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hEvalEq85
  linear_combination hEvalEq85

theorem subring_norm_le_one_of_div {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (hDivisible14 : ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w)
    (f : (PadicAlgCl p)[X]) (hf : ∀ n, f.coeff n ∈ O) {C : PadicAlgCl p} (hC : C ∈ O)
    (hCNonneg : C ≠ 0) (N : ℕ) (hN : ∀ n < N, ‖f.coeff n‖ ≤ ‖C‖) :
    ∃ P R : (PadicAlgCl p)[X], (∀ n, P.coeff n ∈ O) ∧ (∀ n, R.coeff n ∈ O) ∧
      f = Polynomial.C C * P + X ^ N * R := by
  have key : ∀ n, ∃ w ∈ O, n < N → f.coeff n = C * w := by
    intro n
    by_cases h : n < N
    · obtain ⟨w, hw, e⟩ := hDivisible14 _ (hf n) C hC hCNonneg (hN n h)
      exact ⟨w, hw, fun _ => e⟩
    · exact ⟨0, O.zero_mem, fun h' => absurd h' h⟩
  choose w hw hwe using key
  have hc : ∀ (s : Finset ℕ) (a : ℕ → PadicAlgCl p) (n : ℕ),
      (∑ i ∈ s, Polynomial.C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
    intro s a n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (w n) * X ^ n,
    ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (n + N)) * X ^ n,
    ?_, ?_, ?_⟩
  · intro n
    rw [hc]
    split_ifs
    · exact hw n
    · exact O.zero_mem
  · intro n
    rw [hc]
    split_ifs
    · exact hf _
    · exact O.zero_mem
  · ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hc, hc]
    by_cases hn : n < N
    · have h1 : ¬ N ≤ n := by omega
      rw [if_pos (Finset.mem_range.mpr hn), if_neg h1, add_zero]
      exact hwe n hn
    · have h1 : N ≤ n := by omega
      rw [if_neg (fun h => hn (Finset.mem_range.mp h)), mul_zero, zero_add, if_pos h1,
        Nat.sub_add_cancel h1]
      split_ifs with h2
      · rfl
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Finset.mem_range] at h2
        omega

theorem noetherian_valuation_pow_bound {F : Type} [Field F] (T : Subring F) [IsNoetherianRing T]
    (w : Valuation F Γ) (hT : ∀ g ∈ T, w g ≤ 1) {a c y : F} (ha : a ∈ T) (hc : c ∈ T)
    (hy : y ∈ T) (hy1 : w y < 1)
    (h : ∀ N : ℕ, ∃ q ∈ T, w q < 1 ∧ ∃ P ∈ T, ∃ R ∈ T, (1 - q) * a = c * P + y ^ N * R) :
    ∃ s ∈ T, ∃ m ∈ T, w (s - 1) < 1 ∧ s * a = c * m := by
  let I : Ideal T :=
    { carrier := {g | w (g : F) < 1}
      add_mem' := fun {g g'} hg hg' => by
        show w ((g : F) + g') < 1
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt hg hg')
      zero_mem' := by
        show w ((0 : T) : F) < 1
        simp
      smul_mem' := fun t g hg => by
        show w ((t : F) * g) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hT t t.2)) hg }
  have key : ∀ N : ℕ, (⟨a, ha⟩ : T) ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
    intro N
    obtain ⟨q, hq, hQOne3, P, hP, R, hR, hqa⟩ := h N
    have hyPowMem : (⟨y, hy⟩ : T) ^ N ∈ I ^ N :=
      Ideal.pow_mem_pow (show (⟨y, hy⟩ : T) ∈ I from hy1) N
    have h1 : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
      have e : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ =
          (⟨c, hc⟩ : T) * ⟨P, hP⟩ + (⟨y, hy⟩ : T) ^ N * ⟨R, hR⟩ :=
        Subtype.ext (by push_cast; exact hqa)
      rw [e]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hyPowMem))
    have hqPowMem : (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show (⟨q, hq⟩ : T) ∈ I from hQOne3) N))
    have e2 : (⟨a, ha⟩ : T) = (∑ i ∈ Finset.range N, (⟨q, hq⟩ : T) ^ i) *
        ((1 - ⟨q, hq⟩) * ⟨a, ha⟩) + (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ := by
      rw [← mul_assoc, geom_sum_mul_neg]; ring
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) hqPowMem
  obtain ⟨r, hr, hrx⟩ := mem_of_forall_ideal_pow I (⟨c, hc⟩ : T) ⟨a, ha⟩ key
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrx
  refine ⟨((1 - r : T) : F), (1 - r : T).2, (m : F), m.2, ?_, ?_⟩
  · have e : ((1 - r : T) : F) - 1 = -(r : F) := by push_cast; ring
    rw [e, Valuation.map_neg]
    exact hr
  · have e := congrArg (fun t : T => (t : F)) hm
    push_cast at e ⊢
    linear_combination -e

theorem relation_coeff_valuation_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (z η : F) :
    (IsNoetherianRing O → IsNoetherianRing (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) →
        MvPolynomial.aeval ![z, 0, η] P ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ f : (PadicAlgCl p)[X], (∀ n, f.coeff n ∈ O) → aeval z f ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, ∃ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) ∧
        g = MvPolynomial.aeval ![z, 0, η] P := by
  set ev := MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]
    with hEvalEq85
  have key : ∀ Q : MvPolynomial (Fin 3) O,
      ev Q = MvPolynomial.aeval ![z, 0, η] (MvPolynomial.map O.subtype Q) := by
    intro Q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro P hP
    have hmem : P ∈ Set.range (MvPolynomial.map (σ := Fin 3) O.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    obtain ⟨Q, rfl⟩ := hmem
    exact ⟨Q, key Q⟩
  · intro f hf
    rw [Polynomial.aeval_eq_sum_range]
    refine Subring.sum_mem _ fun n _ => ?_
    have hc : algebraMap (PadicAlgCl p) F (f.coeff n) ∈ ev.range :=
      ⟨MvPolynomial.C ⟨_, hf n⟩, by simp [hEvalEq85]⟩
    have hz : z ∈ ev.range := ⟨MvPolynomial.X 0, by simp [hEvalEq85]⟩
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hc (Subring.pow_mem _ hz n)
  · rintro g ⟨Q, rfl⟩
    refine ⟨MvPolynomial.map O.subtype Q, fun m => ?_, key Q⟩
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2

theorem relation_eval_vanish {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (x : Fin 3 → F)
    (hx : ∀ i, w (x i) ≤ 1) : w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le w (fun d _ => ?_)
  rw [w.map_mul, map_prod]
  refine mul_le_one' (hw1 _ (hP d)) (Finset.prod_le_one' (fun i _ => ?_))
  rw [map_pow]
  exact pow_le_one' (hx i) _

theorem relation_lead_coeff_unit {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [valuation_algebra_map_eq_mk2 v hr hn ht]
  have one : (1 : Γ) = mk 0 0 := rfl
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [one, mk_le_mk_iff5]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [one, mk_le_mk_iff5] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem valuation_base_point_lt_one_of_admissible_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius c 0 ρ) : H.v 0 ρ z < 1 := by
  have hRhoNe12 : ρ ≠ 0 := hρ.2.1
  have hRhoNeZero10 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hRhoNe12
  have hg := H.ultrametric2 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  have hz : H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ) * H.v 0 ρ (algebraMap _ F ρ) := by
    rw [← Valuation.map_mul, div_mul_cancel₀ _ hRhoNeZero10]
  rw [hz, hg, one_mul]
  exact ((relation_lead_coeff_unit _ (H.real 0 ρ) (H.norm 0 ρ) ρ).2 hρ.2.2.1)

theorem relation_ideal_mem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1)
    (h2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) : v (MvPolynomial.aeval x P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_lt one_ne_zero fun d _ => ?_
  by_cases hDegZero9 : d = 0
  · subst hDegZero9
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    exact h2 _ h0
  obtain ⟨j, hj⟩ : ∃ j, j ∈ d.support := by
    by_contra hc
    push Not at hc
    apply hDegZero9
    ext i
    simpa using hc i
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdj
  have hValPowLt : v (x j ^ d j) < 1 := by
    rw [v.map_pow, hk, pow_succ]
    calc v (x j) ^ k * v (x j) ≤ 1 * v (x j) := mul_le_mul' (pow_le_one' (hx j).le k) le_rfl
      _ < 1 := by rw [one_mul]; exact hx j
  have hProdLeOne4 : v (∏ i ∈ d.support.erase j, x i ^ d i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
  rw [← Finset.mul_prod_erase _ _ hj, v.map_mul, v.map_mul]
  calc v (algebraMap _ F (P.coeff d)) * (v (x j ^ d j) * v (∏ i ∈ d.support.erase j, x i ^ d i))
      ≤ 1 * (v (x j ^ d j) * 1) := mul_le_mul' (h1 _ (hP d)) (mul_le_mul' le_rfl hProdLeOne4)
    _ < 1 := by rw [one_mul, mul_one]; exact hValPowLt

theorem relation_contradiction {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : Hypotheses2 D z 0) (hF : H.IsAdapted3 η) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius 0 0 ρ)
    (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (hB0 : ‖B.coeff 0‖ = 1) {C : PadicAlgCl p} (hC : C ≠ 0) {s m : F}
    (hs : s ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hm : m ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hs1 : H.v 0 ρ (s - 1) < 1)
    (heq : s * MvPolynomial.aeval ![z, 0, η] A = algebraMap (PadicAlgCl p) F C * m) :
    MvPolynomial.aeval ![z, 0, η] A / MvPolynomial.aeval ![z, 0, η] B /
      algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η := by
  classical
  set x : Fin 3 → F := ![z, 0, η] with hx
  have hcon := relation_lead_coeff_unit (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  have hxi : ∀ i, H.v 0 ρ (x i) < 1 := by
    intro i
    fin_cases i
    · exact valuation_base_point_lt_one_of_admissible_radius H hρ
    · simp [hx]
    · exact hF.small 0 ρ hρ
  have hx0 : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = x := by simp [hx]
  obtain ⟨S, rfl⟩ := hs
  obtain ⟨M, rfl⟩ := hm
  have hEvalEq85 : ∀ P : MvPolynomial (Fin 3) O,
      MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) x P =
        MvPolynomial.aeval x (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hcoeff : ∀ (P : MvPolynomial (Fin 3) O) m, ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 :=
    fun P m => by rw [MvPolynomial.coeff_map]; exact hO _ (P.coeff m).2
  rw [hEvalEq85 S] at hs1
  rw [hEvalEq85 S, hEvalEq85 M] at heq
  have hZeroMem : (0 : F) ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η := by
    refine ⟨0, 1, by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hs0 : MvPolynomial.aeval x (MvPolynomial.map O.subtype S) ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at hs1
    exact lt_irrefl _ hs1
  have hS0 : ‖(MvPolynomial.map O.subtype S).coeff 0‖ = 1 := by
    refine le_antisymm (hcoeff S 0) (le_of_not_gt fun hlt => ?_)
    have hValAux := relation_ideal_mem (H.v 0 ρ) (fun t => (hcon t).1) (fun t => (hcon t).2)
      x hxi (MvPolynomial.map O.subtype S) (hcoeff S) hlt
    have he := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (by rw [Valuation.map_one]; exact hs1)
    rw [he, Valuation.map_one] at hValAux
    exact lt_irrefl _ hValAux
  by_cases hb : MvPolynomial.aeval x B = 0
  · rw [hb, div_zero, zero_div]
    exact hZeroMem
  have hCMapNe : algebraMap (PadicAlgCl p) F C ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hC
  refine ⟨MvPolynomial.map O.subtype M, MvPolynomial.map O.subtype S * B, hcoeff M,
    fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine norm_finset_sum_le_sup _ _ 1 zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hcoeff S _) (hB _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hS0, hB0, one_mul]
  · rw [hx0, map_mul]
    field_simp
    linear_combination heq

theorem norm_p_lt_one3 {p : ℕ} [Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem valuation_p_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) :
    (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  have h1 : (1 : Γ) = mk 0 0 := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [valuation_algebra_map_eq_mk2 v hr hn h0, h1, mk_le_mk_iff5]
    rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [valuation_algebra_map_eq_mk2 v hr hn h0, h1, ← not_le, mk_le_mk_iff5]
    have : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) ht
    rintro (h | ⟨h, -⟩) <;> linarith

theorem valuation_p_pow_tendsto {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) :
    (∃ ρ : PadicAlgCl p, AdmissibleRadius 0 0 ρ) ∧ ∀ ρ : PadicAlgCl p, AdmissibleRadius 0 0 ρ →
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → H.v 0 ρ (algebraMap _ F t) < 1) ∧ H.v 0 ρ z < 1 := by
  have hp := norm_p_lt_one3 (p := p)
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(p : PadicAlgCl p), Or.inr rfl, hp0, hp, ?_⟩, fun ρ hρ => ?_⟩
  · rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_pos_iff.mpr hp0
  obtain ⟨hle, hlt⟩ := valuation_p_lt_one (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  refine ⟨hle, hlt, ?_⟩
  have hRhoNe12 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ.2.1
  have hg := H.ultrametric2 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  calc H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ * algebraMap _ F ρ) := by
        rw [div_mul_cancel₀ z hRhoNe12]
    _ = H.v 0 ρ (algebraMap _ F ρ) := by rw [map_mul, hg, one_mul]
    _ < 1 := hlt ρ hρ.2.2.1

end approx_log_extension

theorem valuation_p_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z (0 : PadicAlgCl p) η Φ)
    (H : Hypotheses2 D z 0) (hF : H.IsAdapted3 η) {n : F} (hn : n ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η)
    {C : PadicAlgCl p} (hC : C ≠ 0)
    (hWitness : ∀ a ρ, AdmissibleRadius 0 a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η := by
  classical
  simp only [compare_of_coordinate_dependence, Set.mem_ofPred_eq] at hn
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  have hx : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = ![z, 0, η] := by
    simp
  rw [hx] at hWitness ⊢
  obtain ⟨⟨ρ₀, hBoundAux⟩, hcAux⟩ := approx_log_extension.valuation_p_pow_tendsto H
  by_cases hDenomZero : MvPolynomial.aeval ![z, 0, η] B = 0
  · rw [hDenomZero, div_zero, zero_div]
    simp only [compare_of_coordinate_dependence, Set.mem_ofPred_eq]
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hCNeZero3 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
  have hPlaceLe3 : ∀ ρ : PadicAlgCl p, AdmissibleRadius 0 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
    intro ρ hρ
    obtain ⟨h1, -, h3⟩ := hcAux ρ hρ
    have hB1 : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] B) ≤ 1 :=
      approx_log_extension.relation_eval_vanish (H.v 0 ρ) h1 B hB _ (fun i => by
        fin_cases i <;> simp [h3.le, (hF.small 0 ρ hρ).le])
    have e : MvPolynomial.aeval ![z, 0, η] A = (MvPolynomial.aeval ![z, 0, η] A /
        MvPolynomial.aeval ![z, 0, η] B / algebraMap (PadicAlgCl p) F C) *
        algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, 0, η] B := by
      field_simp
    rw [e, map_mul, map_mul]
    calc _ ≤ 1 * H.v 0 ρ (algebraMap (PadicAlgCl p) F C) * 1 :=
          mul_le_mul' (mul_le_mul' (hWitness 0 ρ hρ) le_rfl) hB1
      _ = _ := by rw [one_mul, mul_one]
  obtain ⟨t, ht, hEtaEq10, hunit⟩ := approx_log_extension.valuation_mvEval_le hE H hF
  have hκ : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨O, hOn, hSubring, hOpenAux, hDivisible14⟩ := approx_log_extension.exists_noetherian_subring_containing
    (Φ.coeffs ∪ A.coeffs ∪
      {t, (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹, C, C⁻¹})
  have hPhiCoeffMem2 : ∀ m, Φ.coeff m ∈ O := by
    intro m
    by_cases h0 : Φ.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact hSubring _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hE.int m)
  have hACoeffMem : ∀ m, A.coeff m ∈ O := by
    intro m
    by_cases h0 : A.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact hSubring _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hA m)
  have htMemO : t ∈ O := hSubring t (by simp) ht.le
  have hWMem : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹ ∈ O :=
    hSubring _ (by simp) (by rw [norm_inv, hunit, inv_one])
  obtain ⟨e, hMemWitt, he0, hfe, heSpec⟩ := approx_log_extension.subring_coeffs_comp_mem O Φ hPhiCoeffMem2 htMemO hWMem hEtaEq10
    (inv_mul_cancel₀ hκ)
  have hEtaFixed : η = MvPolynomial.aeval ![z, 0, η] Φ := by
    have h := hE.root
    rwa [hx] at h
  have hApproxBound13 : ∀ N (ρ : PadicAlgCl p), AdmissibleRadius 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N := by
    intro N ρ hρ
    obtain ⟨h1, h2, h3⟩ := hcAux ρ hρ
    obtain ⟨q, hQSmall, hq⟩ := hfe N
    obtain ⟨Q, -, -, -, hb⟩ := approx_log_extension.valuation_eval_integral_le O hOpenAux (H.v 0 ρ) h1 h2 Φ hPhiCoeffMem2
      hE.one h3 (hF.small 0 ρ hρ) hEtaFixed N (e N) q (hMemWitt N) (by rw [he0 N]; exact ht) hQSmall hq
    exact hb
  have hCoeffNormLe3 : ∀ N n, n < N → ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ :=
    fun N n hn => approx_log_extension.valuation_series_limit H hF e (fun N n => hOpenAux _ (hMemWitt N n))
      (fun N => by
        obtain ⟨q, hQSmall, hq⟩ := heSpec N
        exact ⟨q, fun n => hOpenAux _ (hQSmall n), hq⟩)
      hApproxBound13 A hA hC hPlaceLe3 N n hn
  obtain ⟨hTPow, hTop, hAuxEstimate, hDegreeEstimate⟩ := approx_log_extension.relation_coeff_valuation_le (F := F) O z η
  have := hTPow hOn
  obtain ⟨g1, g2, hgSpec⟩ := hcAux ρ₀ hBoundAux
  have hRangeValLe : ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, H.v 0 ρ₀ g ≤ 1 := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := hDegreeEstimate g hg
    exact approx_log_extension.relation_eval_vanish (H.v 0 ρ₀) g1 P (fun m => hOpenAux _ (hP m)) _
      (fun i => by fin_cases i <;> simp [hgSpec.le, (hF.small 0 ρ₀ hBoundAux).le])
  by_cases hCLtOne : ‖C‖ < 1
  · have hCMemO : C ∈ O := hSubring C (by simp) hCLtOne.le
    have hCMemRange : algebraMap (PadicAlgCl p) F C ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using hTop (MvPolynomial.C C) (fun m => by
        rw [MvPolynomial.coeff_C]
        split_ifs
        exacts [hCMemO, O.zero_mem])
    have hzMemRange : z ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using hTop (MvPolynomial.X 0) (fun m => by
        rw [MvPolynomial.coeff_X']
        split_ifs
        exacts [O.one_mem, O.zero_mem])
    obtain ⟨s, hs, m, hm, hs1, heq⟩ := approx_log_extension.noetherian_valuation_pow_bound _ (H.v 0 ρ₀) hRangeValLe
      (hTop A hACoeffMem) hCMemRange hzMemRange hgSpec (fun N => by
        obtain ⟨q, hQSmall, hq⟩ := hfe N
        obtain ⟨Q, hMemO, hQLower, hIdealEq, -⟩ := approx_log_extension.valuation_eval_integral_le O hOpenAux (H.v 0 ρ₀)
          g1 g2 Φ hPhiCoeffMem2 hE.one hgSpec (hF.small 0 ρ₀ hBoundAux) hEtaFixed N (e N) q (hMemWitt N)
          (by rw [he0 N]; exact ht) hQSmall hq
        obtain ⟨hfLocal, G, hGSpec, hRemainderEq⟩ :=
          approx_log_extension.valuation_remainder_lt O A hACoeffMem (e N) (hMemWitt N) z η
        obtain ⟨hPMem, hRMem, hP1, hR1, hsplit⟩ :=
          approx_log_extension.subring_norm_le_one_of_div O hDivisible14 _ hfLocal hCMemO hC N (hCoeffNormLe3 N)
        refine ⟨_, hTop Q hMemO, hQLower, _, mul_mem (sub_mem (one_mem _) (hTop Q hMemO)) (hAuxEstimate hPMem hP1), _,
          add_mem (mul_mem (sub_mem (one_mem _) (hTop Q hMemO)) (hAuxEstimate hRMem hR1))
            (mul_mem (hAuxEstimate q hQSmall) (hTop G hGSpec)), ?_⟩
        have hfz : aeval z (MvPolynomial.aeval ![X, 0, e N] A) =
            algebraMap (PadicAlgCl p) F C * aeval z hPMem + z ^ N * aeval z hRMem := by
          rw [hsplit]
          simp
        linear_combination (1 - MvPolynomial.aeval ![z, 0, η] Q) * hRemainderEq +
          (1 - MvPolynomial.aeval ![z, 0, η] Q) * hfz + MvPolynomial.aeval ![z, 0, η] G * hIdealEq)
    exact approx_log_extension.relation_contradiction H hF hBoundAux O hOpenAux A B hB hB0 hC hs hm hs1 heq
  · have hCInvNormLe : ‖C⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.mp hCLtOne)
    have hInvCMem : C⁻¹ ∈ O := hSubring _ (by simp) hCInvNormLe
    refine approx_log_extension.relation_contradiction H hF hBoundAux O hOpenAux A B hB hB0 hC (one_mem _)
      (hTop (C⁻¹ • A) (fun m => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_mem hInvCMem (hACoeffMem m))) (by simp) ?_
    rw [map_smul, one_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC, map_one,
      one_mul]

namespace basic_bound_assembly

def exponentDifferenceCoeff {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) : PadicAlgCl p :=
  ∑ m ∈ G.support.filter (fun m => (m 0 : ℤ) - m 1 = k), G.coeff m * c ^ min (m 0) (m 1)

def wt {p : ℕ} [Fact p.Prime] (c ρ : PadicAlgCl p) (k : ℤ) : ℝ :=
  if 0 ≤ k then ‖ρ‖ ^ k.toNat else (‖c‖ / ‖ρ‖) ^ (-k).toNat

theorem subring_closure_norm_le_one {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)} (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    {x : PadicAlgCl p} (hx : x ∈ Subring.closure S) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_add_le_max2 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem coeffs_mem_closure {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (S : Set (PadicAlgCl p))
    (h : ((P.support.image P.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ⊆ S) (m : Fin 3 →₀ ℕ) :
    P.coeff m ∈ Subring.closure S := by
  by_cases hm : m ∈ P.support
  · exact Subring.subset_closure (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
  · rw [show P.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hm]
    exact zero_mem _

theorem coeff_mul_mem_subring3 {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p)) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, P.coeff m ∈ baseRing3) (hQ : ∀ m, Q.coeff m ∈ baseRing3) (m : Fin 3 →₀ ℕ) :
    (P * Q).coeff m ∈ baseRing3 := by
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)

theorem le_exponent_sum_of_mem_mul_support {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP a ha
  simp only [Finsupp.add_apply]
  omega

theorem le_exponent_sum_of_mem_add_support {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) (hQ : ∀ m ∈ Q.support, M ≤ m 0 + m 1) :
    ∀ m ∈ (P + Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem norm_one_sub_eq_one {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  apply le_antisymm
  · have := norm_add_le_max2 (p := p) 1 (-x)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hx.le)
  · have := norm_add_le_max2 (p := p) (1 - x) x
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hx)

theorem exists_pow_norm_lt {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hRhoNe12 : ρ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hρ]; simp)
  have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hRhoNe12
  have h1 : ‖ρ‖ < 1 := by nlinarith
  refine ⟨ρ, Or.inr rfl, hRhoNe12, h1, ?_⟩
  rw [norm_zero, max_eq_right hpos.le]
  nlinarith

theorem weightedNorm_add_le {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A * B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_finset_sum_le_sup _ _ 1 zero_le_one fun x _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one

theorem weightedNorm_mul_le {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A + B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (norm_add_le_max2 _ _).trans (max_le (hA m) (hB m))

theorem norm_coeff_zero_mul_eq_one {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) : ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq] at hA hB ⊢
  rw [map_mul, norm_mul, hA, hB, one_mul]

theorem valuation_weighted_eval_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : (0 : F) ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem valuation_weighted_term_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {x y : F} (hx : x ∈ compare_of_coordinate_dependence z c η) (hy : y ∈ compare_of_coordinate_dependence z c η) :
    x * y ∈ compare_of_coordinate_dependence z c η ∧ x + y ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A1, denom1, hA1, hB1, hc1, rfl⟩ := hx
  obtain ⟨A2, denom2, hA2, hB2Spec, hc2, rfl⟩ := hy
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] denom1 = 0
  · rw [h1, div_zero, zero_mul, zero_add]
    exact ⟨valuation_weighted_eval_le, A2, denom2, hA2, hB2Spec, hc2, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] denom2 = 0
  · rw [h2, div_zero, mul_zero, add_zero]
    exact ⟨valuation_weighted_eval_le, A1, denom1, hA1, hB1, hc1, rfl⟩
  refine ⟨⟨A1 * A2, denom1 * denom2, weightedNorm_add_le _ _ hA1 hA2,
    weightedNorm_add_le _ _ hB1 hB2Spec, norm_coeff_zero_mul_eq_one _ _ hc1 hc2, ?_⟩,
    ⟨A1 * denom2 + A2 * denom1, denom1 * denom2, weightedNorm_mul_le _ _
      (weightedNorm_add_le _ _ hA1 hB2Spec) (weightedNorm_add_le _ _ hA2 hB1),
    weightedNorm_add_le _ _ hB1 hB2Spec, norm_coeff_zero_mul_eq_one _ _ hc1 hc2, ?_⟩⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring

theorem valuation_weighted_sum_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [valuation_algebra_map_eq_mk2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl, mk_le_mk_iff5]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem valuation_algebra_map_lt_one_of_norm_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [valuation_algebra_map_eq_mk2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl,
    lt_iff_not_ge, mk_le_mk_iff5]
  have hl := Real.log_neg (norm_pos_iff.mpr h0) ht
  rintro (h | ⟨h, -⟩) <;> linarith

theorem valuation_algebra_map_eq_one_of_norm_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [valuation_algebra_map_eq_mk2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, ht, Real.log_one]
  rfl

theorem valuation_weighted_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius c 0 ρ) :
    H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ) = 1 := by
  have h := H.ultrametric2 0 ρ hρ X
  rw [aeval_X, map_zero, sub_zero, Polynomial.support_X, Finset.sup_singleton, coeff_X_one,
    map_one, map_one] at h
  exact h

theorem valuation_weighted_cancel {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x y e : F) (θ : Γ) (hx : v x ≤ θ)
    (hy : v y ≤ θ) (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m, ‖G.coeff m‖ ≤ 1) (b : Γ)
    (hb : ∀ m ∈ G.support, θ ^ (m 0 + m 1) * v e ^ m 2 ≤ b) :
    v (MvPolynomial.aeval ![x, y, e] G) ≤ b := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m hm => ?_
  rw [Fin.prod_univ_three, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_pow]
  refine le_trans ?_ (hb m hm)
  rw [pow_add]
  calc v (algebraMap (PadicAlgCl p) F (G.coeff m)) *
        (v (![x, y, e] 0) ^ m 0 * v (![x, y, e] 1) ^ m 1 * v (![x, y, e] 2) ^ m 2)
      ≤ 1 * (θ ^ m 0 * θ ^ m 1 * v e ^ m 2) :=
        mul_le_mul' (hc _ (hG m))
          (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hx _) (pow_le_pow_left' hy _)) le_rfl)
    _ = θ ^ m 0 * θ ^ m 1 * v e ^ m 2 := one_mul _

theorem valuation_weighted_contra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius c 0 ρ)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 ∧
      (‖A.coeff 0‖ = 1 → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) ∧
      ∀ N : ℕ, (∀ m ∈ A.support, N < m 0 + m 1) →
        H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1) := by
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => valuation_weighted_sum_le H 0 ρ ht
  have hRhoNe12 : ρ ≠ 0 := hρ.2.1
  have hRhoNeZero10 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hRhoNe12
  have hq := valuation_weighted_ne_zero H hρ
  have hValZEq : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) :=
    calc H.v 0 ρ z
        = H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ) := by
          rw [div_mul_cancel₀ _ hRhoNeZero10]
      _ = _ := by rw [map_mul, hq, one_mul]
  have hzValLt : H.v 0 ρ z < 1 := hValZEq ▸ valuation_algebra_map_lt_one_of_norm_lt_one H 0 ρ hρ.2.2.1
  have hNormRatioLt : ‖c / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hRhoNe12)]
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hvc : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have e : algebraMap (PadicAlgCl p) F c / z =
        algebraMap (PadicAlgCl p) F (c / ρ) / (z / algebraMap (PadicAlgCl p) F ρ) := by
      rw [map_div₀, div_div_div_cancel_right₀ hRhoNeZero10]
    rw [e, map_div₀, hq, div_one]
    exact valuation_algebra_map_lt_one_of_norm_lt_one H 0 ρ hNormRatioLt
  have hη := hF.small 0 ρ hρ
  have hMaxValLe : max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ≤ 1 :=
    max_le hzValLt.le hvc.le
  have key := valuation_weighted_cancel (H.v 0 ρ) z (algebraMap (PadicAlgCl p) F c / z) η
    (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)))
    (le_max_left _ _) (le_max_right _ _) hc1
  refine ⟨key A hA 1 fun m _ => mul_le_one' (pow_le_one' hMaxValLe _) (pow_le_one' hη.le _), ?_, ?_⟩
  · intro h1
    have hA' : ∀ m, ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · rw [sub_zero]
        exact hA m
    have hsupp : ∀ m ∈ (A - MvPolynomial.C (A.coeff 0)).support, m ≠ 0 := by
      intro m hm h
      subst h
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
        sub_self] at hm
      exact hm rfl
    have hμ : max (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z))) (H.v 0 ρ η) < 1 :=
      max_lt (max_lt hzValLt hvc) hη
    have hlt : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (A - MvPolynomial.C (A.coeff 0))) < 1 := by
      refine lt_of_le_of_lt (key _ hA' _ fun m hm => ?_) hμ
      by_cases hs : m 0 + m 1 = 0
      · have hMTwoNeZero : m 2 ≠ 0 := by
          intro h2
          apply hsupp m hm
          ext i
          fin_cases i <;> simp <;> omega
        rw [hs, pow_zero, one_mul]
        exact ((pow_le_pow_right_of_le_one' hη.le (Nat.one_le_iff_ne_zero.mpr hMTwoNeZero)).trans_eq
          (pow_one _)).trans (le_max_right _ _)
      · exact mul_le_one' (((pow_le_pow_right_of_le_one' hMaxValLe
          (Nat.one_le_iff_ne_zero.mpr hs)).trans_eq (pow_one _)).trans (le_max_left _ _))
          (pow_le_one' hη.le _)
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
          (A - MvPolynomial.C (A.coeff 0)) + algebraMap (PadicAlgCl p) F (A.coeff 0) := by
      rw [map_sub, MvPolynomial.aeval_C, sub_add_cancel]
    have hValEq := valuation_algebra_map_eq_one_of_norm_eq_one H 0 ρ h1
    rw [hsplit, (H.v 0 ρ).map_add_eq_of_lt_right (hlt.trans_eq hValEq.symm), hValEq]
  · intro N hN
    exact key A hA _ fun m hm =>
      mul_le_one' (pow_le_pow_right_of_le_one' hMaxValLe (hN m hm)) (pow_le_one' hη.le _)

theorem norm_prod_ge_one {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (hs : ∀ r ∈ s, 1 ≤ ‖r‖) :
    ‖((s.map fun r => X - C r).prod).coeff 1‖ ≤ ‖((s.map fun r => X - C r).prod).coeff 0‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    set P := (s.map fun r => X - C r).prod
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_coeff_zero,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X_sub_C]
    have h0 : ‖P.coeff 0 * (X - C a).coeff 0‖ = ‖P.coeff 0‖ * ‖a‖ := by
      simp [norm_mul, norm_neg]
    rw [h0, sub_eq_add_neg]
    refine (norm_add_le_max2 _ _).trans (max_le ?_ ?_)
    · nlinarith [norm_nonneg (P.coeff 0)]
    · rw [norm_neg, norm_mul]
      nlinarith [norm_nonneg a]

theorem hensel_root_of_unit_linear_coeff {p : ℕ} [Fact p.Prime] (f : (PadicAlgCl p)[X])
    (h1 : ‖f.coeff 1‖ = 1) (h0 : ‖f.coeff 0‖ < 1) : ∃ r ∈ f.roots, ‖r‖ < 1 := by
  by_contra! hno
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p) (p := f))
  have hP := norm_prod_ge_one f.roots hno
  have e1 : f.coeff 1 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 1 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have e0 : f.coeff 0 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 0 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have : ‖f.coeff 1‖ ≤ ‖f.coeff 0‖ := by
    rw [e1, e0, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  linarith

def specializedPoly {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (PadicAlgCl p)[X] :=
  ∑ d ∈ Φ.support, C (Φ.coeff d * 0 ^ d 0 * 0 ^ d 1) * X ^ d 2

theorem specializedPoly_eval {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t : PadicAlgCl p) : (specializedPoly Φ).eval t = MvPolynomial.eval ![0, 0, t] Φ := by
  rw [MvPolynomial.eval_eq', specializedPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, mul_assoc]

theorem specializedPoly_coeff {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (k : ℕ) : (specializedPoly Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  rw [specializedPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 2 k)]
  · simp
  · intro d _ hd
    split_ifs with hk
    · by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · exfalso
          apply hd
          ext i
          fin_cases i <;> simp [h0, h1, hk]
        · simp [zero_pow h1]
      · simp [zero_pow h0]
    · rfl
  · intro hk
    simp [MvPolynomial.notMem_support_iff.mp hk]

theorem specializedPoly_has_root {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t := by
  obtain ⟨r, hr, hr1⟩ := hensel_root_of_unit_linear_coeff (X - specializedPoly Φ) (by
      rw [coeff_sub, coeff_X_one, specializedPoly_coeff]
      exact norm_one_sub_eq_one h1) (by
      rw [coeff_sub, coeff_X_zero, specializedPoly_coeff, Finsupp.single_zero, zero_sub,
        norm_neg]
      exact h0)
  refine ⟨r, hr1, ?_⟩
  have := (mem_roots'.mp hr).2
  rw [IsRoot, eval_sub, eval_X, specializedPoly_eval, sub_eq_zero] at this
  exact this.symm

def coeffSubring2 {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p)) :
    Subring (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | (∀ m, P.coeff m ∈ baseRing3) ∧ ∀ m ∈ P.support, m 2 = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨coeff_mul_mem_subring3 baseRing3 a b ha.1 hb.1, fun m hm => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    simp [ha.2 x hx, hb.2 y hy]
  one_mem' := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_one]
      split_ifs
      · exact baseRing3.one_mem
      · exact baseRing3.zero_mem
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h
      · rw [← h]; rfl
      · exact absurd rfl hm
  add_mem' {a b} ha hb := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_add]; exact baseRing3.add_mem (ha.1 m) (hb.1 m)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha.2 m h
      · exact hb.2 m h
  zero_mem' := ⟨fun m => by simp [baseRing3.zero_mem], fun m hm => by simp at hm⟩
  neg_mem' {a} ha := ⟨fun m => by rw [MvPolynomial.coeff_neg]; exact baseRing3.neg_mem (ha.1 m),
    fun m hm => ha.2 m (by simpa using hm)⟩

theorem mem_coeffSubring_iff2 {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ coeffSubring2 baseRing3 ↔ (∀ m, P.coeff m ∈ baseRing3) ∧ ∀ m ∈ P.support, m 2 = 0 :=
  Iff.rfl

theorem C_mem_coeffSubring {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p))
    {a : PadicAlgCl p} (ha : a ∈ baseRing3) : MvPolynomial.C a ∈ coeffSubring2 baseRing3 := by
  refine (mem_coeffSubring_iff2 baseRing3 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact baseRing3.zero_mem
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; rfl
    · exact absurd rfl hm

theorem X_mem_coeffSubring {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p))
    (i : Fin 3) (hi : i ≠ 2) : MvPolynomial.X i ∈ coeffSubring2 baseRing3 := by
  refine (mem_coeffSubring_iff2 baseRing3 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_X']
    split_ifs
    · exact baseRing3.one_mem
    · exact baseRing3.zero_mem
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.single_apply, if_neg hi]

theorem aeval_mem_coeffSubring {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ baseRing3)
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) (he : e ∈ coeffSubring2 baseRing3) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
      MvPolynomial.X 1, e] Φ ∈ coeffSubring2 baseRing3 := by
  rw [Φ.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine Subring.mul_mem _ (C_mem_coeffSubring baseRing3 (hΦ m))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  fin_cases i
  · exact X_mem_coeffSubring baseRing3 0 (by decide)
  · exact X_mem_coeffSubring baseRing3 1 (by decide)
  · exact he

theorem totalDegree_mul_le_add {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (P Q : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m ∈ P.support, a ≤ m 0 + m 1)
    (hQ : ∀ m ∈ Q.support, b ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, a + b ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP x hx
  have := hQ y hy
  simp only [Finsupp.add_apply]
  omega

def relationIdeal (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))

theorem mem_relationIdeal_iff {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ relationIdeal p ↔ ∀ m ∈ P.support, 1 ≤ m 0 + m 1 := by
  rw [relationIdeal, MvPolynomial.mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h0 : m 0 = 0
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨0, by simp, h0⟩

def homogLeadPoly {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X] Φ

def homogTailPoly {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (PadicAlgCl p) :=
  MvPolynomial.aeval ![0, 0, Polynomial.X] Φ

theorem homogLeadPoly_eval {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (homogLeadPoly Φ).eval e = MvPolynomial.bind₁
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] Φ := by
  have h : (Polynomial.evalRingHom e).comp (MvPolynomial.aeval
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
        Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem homogTailPoly_eval {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s : PadicAlgCl p) :
    (homogTailPoly Φ).eval s = MvPolynomial.eval ![0, 0, s] Φ := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] Polynomial (PadicAlgCl p)).toRingHom =
      MvPolynomial.eval ![0, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem homogLeadPoly_add_tail {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (homogLeadPoly Φ).map (Ideal.Quotient.mk (relationIdeal p)) =
      (homogTailPoly Φ).map
        ((Ideal.Quotient.mk (relationIdeal p)).comp MvPolynomial.C) := by
  have h0 : Ideal.Quotient.mk (relationIdeal p) (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp, rfl⟩)
  have h1 : Ideal.Quotient.mk (relationIdeal p) (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp, rfl⟩)
  have h : (Polynomial.mapRingHom (Ideal.Quotient.mk (relationIdeal p))).comp
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.X] : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk (relationIdeal p)).comp
        MvPolynomial.C)).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
          MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
            Polynomial (PadicAlgCl p)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [h0, h1]
  exact RingHom.congr_fun h Φ

theorem poly_coeff_mem_ideal {p : ℕ} [Fact p.Prime]
    (polyCoeffs : Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))) (φ : Polynomial (PadicAlgCl p))
    (h : polyCoeffs.map (Ideal.Quotient.mk (relationIdeal p)) =
      φ.map ((Ideal.Quotient.mk (relationIdeal p)).comp MvPolynomial.C))
    (s : PadicAlgCl p) :
    polyCoeffs.eval (MvPolynomial.C s) - MvPolynomial.C (φ.eval s) ∈ relationIdeal p := by
  rw [← Ideal.Quotient.eq]
  have h1 := Polynomial.eval₂_hom (p := polyCoeffs) (Ideal.Quotient.mk (relationIdeal p))
    (MvPolynomial.C s)
  have h2 := Polynomial.eval₂_hom (p := φ)
    ((Ideal.Quotient.mk (relationIdeal p)).comp MvPolynomial.C) s
  rw [← Polynomial.eval_map] at h1 h2
  rw [← h1, h]
  exact h2

theorem homogLeadPoly_coeff {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℕ) :
    (homogTailPoly Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  have key : ∀ m : Fin 3 →₀ ℕ, (MvPolynomial.aeval ![0, 0, Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m)) : Polynomial (PadicAlgCl p)).coeff k =
      if m = Finsupp.single 2 k then Φ.coeff m else 0 := by
    intro m
    have hiff : m = Finsupp.single 2 k ↔ m 0 = 0 ∧ m 1 = 0 ∧ m 2 = k := by
      constructor
      · rintro rfl
        simp [Finsupp.single_apply]
      · rintro ⟨a, b, c⟩
        ext i
        fin_cases i <;> simp [a, b, c, Finsupp.single_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [hiff]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · simp [h0, h1, Polynomial.coeff_C_mul_X_pow, eq_comm]
      · simp [h1, zero_pow h1]
    · simp [h0, zero_pow h0]
  unfold homogTailPoly
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_congr rfl fun m _ => key m,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem norm_sum_le_of_forall {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max2 _ _).trans_lt (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem homogLeadPoly_root_exists {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) : ‖(homogTailPoly Φ).derivative.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply norm_sum_le_of_forall
  intro i _
  rw [Polynomial.coeff_derivative, homogLeadPoly_coeff, norm_mul, norm_mul, norm_pow]
  have hn : ‖((i : PadicAlgCl p) + 1)‖ ≤ 1 :=
    subring_closure_norm_le_one (S := ∅) (by simp)
      (Subring.add_mem _ (natCast_mem _ i) (Subring.one_mem _))
  rcases i with _ | i
  · simpa using h1
  · calc ‖Φ.coeff (Finsupp.single 2 (i + 1 + 1))‖ * ‖((((i + 1 : ℕ)) : PadicAlgCl p) + 1)‖ *
          ‖t‖ ^ (i + 1) ≤ 1 * 1 * ‖t‖ ^ (i + 1) := by
          gcongr
          exact hint _
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero i)

def twoParamEval {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t v : PadicAlgCl p) : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)
  | 0 => MvPolynomial.C t
  | N + 1 => twoParamEval Φ t v N + MvPolynomial.C v *
      ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N)

theorem twoParamEval_mem_subring {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (baseRing3 : Subring (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ baseRing3) (t v : PadicAlgCl p)
    (ht : t ∈ baseRing3) (hWitness : v ∈ baseRing3) (hEtaEq10 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (huv : v * (1 - (homogTailPoly Φ).derivative.eval t) = 1) (N : ℕ) :
    twoParamEval Φ t v N ∈ coeffSubring2 baseRing3 ∧
      twoParamEval Φ t v N - MvPolynomial.C t ∈ relationIdeal p ∧
      ∀ m ∈ ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N).support, N + 1 ≤ m 0 + m 1 := by
  induction N with
  | zero =>
    refine ⟨C_mem_coeffSubring baseRing3 ht, by simp [twoParamEval], ?_⟩
    rw [zero_add, ← mem_relationIdeal_iff]
    have := poly_coeff_mem_ideal _ _ (homogLeadPoly_add_tail Φ) t
    rwa [homogTailPoly_eval, hEtaEq10] at this
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hEvalSubMem : (homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N ∈ relationIdeal p :=
      (mem_relationIdeal_iff _).mpr fun m hm => le_trans (by omega) (h3 m hm)
    have hEvalSubMemAux : (homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N ∈ coeffSubring2 baseRing3 := by
      refine Subring.sub_mem _ ?_ h1
      rw [homogLeadPoly_eval]
      exact aeval_mem_coeffSubring baseRing3 Φ hΦ _ h1
    have hDiffMem16 : twoParamEval Φ t v (N + 1) = twoParamEval Φ t v N +
        MvPolynomial.C v * ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
          twoParamEval Φ t v N) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hDiffMem16]
      exact Subring.add_mem _ h1 (Subring.mul_mem _ (C_mem_coeffSubring baseRing3 hWitness) hEvalSubMemAux)
    · rw [hDiffMem16, add_sub_right_comm]
      exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ hEvalSubMem)
    · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (homogLeadPoly Φ)
        (twoParamEval Φ t v N) (MvPolynomial.C v *
          ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
            twoParamEval Φ t v N))
      have hQ : (homogLeadPoly Φ).derivative.eval (twoParamEval Φ t v N) -
          MvPolynomial.C ((homogTailPoly Φ).derivative.eval t) ∈
            relationIdeal p := by
        have hsplit := Ideal.add_mem _ (show (homogLeadPoly Φ).derivative.eval
            (twoParamEval Φ t v N) - (homogLeadPoly Φ).derivative.eval
              (MvPolynomial.C t) ∈ relationIdeal p from by
            obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (twoParamEval Φ t v N)
              (MvPolynomial.C t) (homogLeadPoly Φ).derivative
            rw [hc]
            exact Ideal.mul_mem_right _ _ h2)
          (poly_coeff_mem_ideal (homogLeadPoly Φ).derivative
            (homogTailPoly Φ).derivative (by
            rw [← Polynomial.derivative_map, homogLeadPoly_add_tail,
              Polynomial.derivative_map]) t)
        rwa [sub_add_sub_cancel] at hsplit
      have huv' : MvPolynomial.C v *
          (1 - MvPolynomial.C ((homogTailPoly Φ).derivative.eval t)) =
            (1 : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
        have := congrArg (MvPolynomial.C (σ := Fin 3)) huv
        simpa [map_mul, map_sub] using this
      rw [hDiffMem16]
      have hMainIdentity : (homogLeadPoly Φ).eval (twoParamEval Φ t v N +
          MvPolynomial.C v * ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
            twoParamEval Φ t v N)) - (twoParamEval Φ t v N +
          MvPolynomial.C v * ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
            twoParamEval Φ t v N)) =
          ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
            twoParamEval Φ t v N) *
            (((homogLeadPoly Φ).derivative.eval (twoParamEval Φ t v N) -
              MvPolynomial.C ((homogTailPoly Φ).derivative.eval t)) *
                MvPolynomial.C v) +
          ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
            twoParamEval Φ t v N) *
            (((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
              twoParamEval Φ t v N) * (k * MvPolynomial.C v ^ 2)) := by
        linear_combination hk - ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
          twoParamEval Φ t v N) * huv'
      rw [hMainIdentity]
      apply le_exponent_sum_of_mem_add_support
      · have := totalDegree_mul_le_add _ _ h3
          (le_exponent_sum_of_mem_mul_support 1 _ (MvPolynomial.C v) ((mem_relationIdeal_iff _).mp hQ))
        intro m hm
        have := this m hm
        omega
      · have := totalDegree_mul_le_add _ _ h3 (le_exponent_sum_of_mem_mul_support (N + 1) _ (k * MvPolynomial.C v ^ 2) h3)
        intro m hm
        have := this m hm
        omega

theorem twoParamEval_root_norm {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) (hEtaEq10 : MvPolynomial.eval ![0, 0, t] Φ = t) :
    ∃ S : Set (PadicAlgCl p), S.Finite ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∃ e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p),
        (∀ N m, (e N).coeff m ∈ Subring.closure S) ∧ (∀ N m, ‖(e N).coeff m‖ ≤ 1) ∧
        (∀ N, ∀ m ∈ (e N).support, m 2 = 0) ∧ (∀ N, ‖(e N).coeff 0‖ < 1) ∧
        (∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) ∧
        ∀ N m, m 0 + m 1 ≤ N → (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m = 0 := by
  have hd := homogLeadPoly_root_exists Φ hint h1 t ht
  have hu : ‖1 - (homogTailPoly Φ).derivative.eval t‖ = 1 := norm_one_sub_eq_one hd
  have hu0 : 1 - (homogTailPoly Φ).derivative.eval t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huv : (1 - (homogTailPoly Φ).derivative.eval t)⁻¹ *
      (1 - (homogTailPoly Φ).derivative.eval t) = 1 := inv_mul_cancel₀ hu0
  have hInvNormLe : ‖(1 - (homogTailPoly Φ).derivative.eval t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hu, inv_one]
  set v := (1 - (homogTailPoly Φ).derivative.eval t)⁻¹ with hvDef
  set S : Set (PadicAlgCl p) :=
    ((Φ.support.image Φ.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ∪ {t, v} with hS
  have hSn : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    simp only [hS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe] at hs
    rcases hs with ⟨m, -, rfl⟩ | rfl | rfl
    · exact hint m
    · exact ht.le
    · exact hInvNormLe
  have hPhiCoeffMem : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    coeffs_mem_closure Φ S Set.subset_union_left
  have hinv := fun N => twoParamEval_mem_subring Φ (Subring.closure S) hPhiCoeffMem t v
    (Subring.subset_closure (by simp [hS])) (Subring.subset_closure (by simp [hS])) hEtaEq10 huv N
  refine ⟨S, (Finset.finite_toSet _).union (Set.toFinite _), hSn,
    twoParamEval Φ t v, fun N m => ((hinv N).1.1 m),
    fun N m => subring_closure_norm_le_one hSn ((hinv N).1.1 m), fun N => (hinv N).1.2, ?_, ?_, ?_⟩
  · intro N
    have h := (mem_relationIdeal_iff _).mp (hinv N).2.1
    have h0 : (twoParamEval Φ t v N - MvPolynomial.C t).coeff 0 = 0 := by
      by_contra hNonzero
      have := h 0 (MvPolynomial.mem_support_iff.mpr hNonzero)
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_eq_zero] at h0
    rw [h0]
    exact ht
  · intro N m hm
    have hSupportBound13 := le_exponent_sum_of_mem_mul_support (N + 1) _ (MvPolynomial.C v) (hinv N).2.2
    have hz : (((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N) * MvPolynomial.C v).coeff m = 0 := by
      by_contra hNonzero
      have := hSupportBound13 m (MvPolynomial.mem_support_iff.mpr hNonzero)
      omega
    show (twoParamEval Φ t v N + MvPolynomial.C v *
      ((homogLeadPoly Φ).eval (twoParamEval Φ t v N) -
        twoParamEval Φ t v N)).coeff m = _
    rw [MvPolynomial.coeff_add, mul_comm, hz, add_zero]
  · intro N m hm
    rw [← homogLeadPoly_eval]
    by_contra hNonzero
    have := (hinv N).2.2 m (MvPolynomial.mem_support_iff.mpr hNonzero)
    omega

theorem coeffSubring_mem_of_coeff {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicClosure p))
    (P : MvPolynomial (Fin 3) (PadicClosure p)) :
    P ∈ (MvPolynomial.map baseRing3.subtype).range ↔ ∀ m, P.coeff m ∈ baseRing3 := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]
      exact baseRing3.zero_mem
    · obtain ⟨y, hy⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← hy]
      exact y.2
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩

theorem mem_supported_univ {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicClosure p)) :
    P ∈ MvPolynomial.supported (PadicClosure p) {i : Fin 3 | i ≠ 2} ↔ ∀ m ∈ P.support, m 2 = 0 := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h m hm
    by_contra h2
    have h2' : (2 : Fin 3) ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩
    exact (h h2') rfl
  · intro h i hi
    obtain ⟨m, hm, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    rintro rfl
    exact Finsupp.mem_support_iff.mp hi (h m hm)

theorem mvPoly_mul_eq_sum {p : ℕ} [Fact p.Prime] (e A : MvPolynomial (Fin 3) (PadicClosure p)) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicClosure p)), MvPolynomial.X 1, e] A =
      ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * e ^ m 2) := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_three, MvPolynomial.algebraMap_eq, mul_assoc]

theorem mvPoly_eq_sum_monomial {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicClosure p)) :
    A = ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
      (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [← mvPoly_mul_eq_sum]
  have hX : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
      Fin 3 → MvPolynomial (Fin 3) (PadicClosure p)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]

theorem norm_sum_le_one {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicClosure p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max2 _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeff_eq_coeff_sum {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicClosure p)) :
    A.coeff (Finsupp.single 2 1) =
      ∑ m ∈ A.support, A.coeff m * if m = Finsupp.single 2 1 then 1 else 0 := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp h

theorem coeff_mul_mem_subring2 {p : ℕ} [Fact p.Prime] (baseRing3 : Subring (PadicAlgCl p)) (A e : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, A.coeff m ∈ baseRing3) (he : ∀ m, e.coeff m ∈ baseRing3) :
    ∃ S : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, S.coeff m ∈ baseRing3) ∧ (∀ m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).coeff m ∈ baseRing3) ∧
      A = MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A + (MvPolynomial.X 2 - e) * S ∧
      ((∀ m ∈ e.support, m 2 = 0) → ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).support, m 2 = 0) ∧
      ((∀ m, ‖A.coeff m‖ ≤ 1) → (∀ m, ‖e.coeff m‖ ≤ 1) → ‖e.coeff 0‖ < 1 →
        ‖S.coeff 0 - A.coeff (Finsupp.single 2 1)‖ < 1) := by
  classical
  have hT : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ baseRing3) →
      P ∈ (MvPolynomial.map baseRing3.subtype).range := fun P h => (coeffSubring_mem_of_coeff baseRing3 P).mpr h
  have hC : ∀ m, (MvPolynomial.C (A.coeff m) : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map baseRing3.subtype).range := by
    intro m
    refine hT _ fun n => ?_
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hA m
    · exact baseRing3.zero_mem
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map baseRing3.subtype).range := fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hE : e ∈ (MvPolynomial.map baseRing3.subtype).range := hT e he
  refine ⟨∑ m ∈ A.support, MvPolynomial.C (A.coeff m) * (MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * e ^ (m 2 - 1 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (coeffSubring_mem_of_coeff baseRing3 _).mp ?_
    refine Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (Subring.sum_mem _ fun i _ => mul_mem (pow_mem (hX 2) _)
      (pow_mem hE _)))
  · refine (coeffSubring_mem_of_coeff baseRing3 _).mp ?_
    rw [mvPoly_mul_eq_sum]
    exact Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (pow_mem hE _))
  · conv_lhs => rw [mvPoly_eq_sum_monomial A]
    rw [mvPoly_mul_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(MvPolynomial.C (A.coeff m) * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1)) * geom_sum₂_mul (MvPolynomial.X 2) e (m 2)
  · intro hMem
    refine (mem_supported_univ _).mp ?_
    have hDenomNe24 := (mem_supported_univ e).mpr hMem
    have hX' : ∀ i : Fin 3, i ≠ 2 → (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
        MvPolynomial.supported (PadicAlgCl p) {i : Fin 3 | i ≠ 2} :=
      fun i hi => MvPolynomial.X_mem_supported.mpr hi
    rw [mvPoly_mul_eq_sum]
    refine Subalgebra.sum_mem _ fun m _ => mul_mem ?_ (mul_mem (mul_mem
      (pow_mem (hX' 0 (by decide)) _) (pow_mem (hX' 1 (by decide)) _)) (pow_mem hDenomNe24 _))
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro hA1 _ he0
    rw [← MvPolynomial.constantCoeff_eq] at he0 ⊢
    simp only [map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    rw [coeff_eq_coeff_sum A, ← Finset.sum_sub_distrib]
    refine norm_sum_le_one _ _ fun m _ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA1 m)).trans_lt ?_
    by_cases hm : m = Finsupp.single 2 1
    · subst hm
      simp
    simp only [hm, ↓reduceIte, sub_zero]
    by_cases h0 : m 0 = 0
    swap
    · simp [zero_pow h0]
    by_cases h1 : m 1 = 0
    swap
    · simp [zero_pow h1]
    have h2 : m 2 ≠ 1 := fun h2 => hm (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
    rw [h0, h1, pow_zero, one_mul, one_mul]
    refine norm_sum_le_one _ _ fun i hi => ?_
    rcases i with _ | i
    · rw [Finset.mem_range] at hi
      rw [pow_zero, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) he0 (by omega)
    · simp

def degreeIdeal2 {p : ℕ} [Fact p.Prime] (N : ℕ) :
    Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | ∀ m ∈ P.support, N < m 0 + m 1}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    exacts [hP m h, hQ m h]
  smul_mem' := by
    intro c P hP m hm
    rw [smul_eq_mul] at hm
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul c P hm)
    have := hP b hb
    simp only [Finsupp.add_apply]
    omega

theorem mem_degreeIdeal_iff {p : ℕ} [Fact p.Prime] (N : ℕ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ degreeIdeal2 N ↔ ∀ m ∈ P.support, N < m 0 + m 1 :=
  Iff.rfl

theorem sub_mem_degree_ideal_of_stable_coeff {p : ℕ} [Fact p.Prime]
    (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) (N : ℕ) :
    ∀ N', N ≤ N' → e N' - e N ∈ degreeIdeal2 N := by
  intro N' hN
  induction N', hN using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ k hk ih =>
    have hDiffMem16 : e (k + 1) - e k ∈ degreeIdeal2 (p := p) N := by
      rw [mem_degreeIdeal_iff]
      intro m hm
      by_contra h
      rw [not_lt] at h
      apply MvPolynomial.mem_support_iff.1 hm
      rw [MvPolynomial.coeff_sub, he k m (by omega), sub_self]
    have := Ideal.add_mem _ hDiffMem16 ih
    rwa [sub_add_sub_cancel] at this

theorem mvPoly_approx_limit {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) :
    ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N →
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N'] A).coeff m = (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A).coeff m := by
  intro N N' m hN hm
  set J := degreeIdeal2 (p := p) N
  have key : (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N']) =
      (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N]) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk]
    apply Ideal.Quotient.eq.2
    fin_cases i
    · simp
    · simp
    · simpa using sub_mem_degree_ideal_of_stable_coeff e he N N' hN
  have h2 := congrArg (fun φ => φ A) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  have hmem := Ideal.Quotient.eq.1 h2
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  by_contra h
  have := (mem_degreeIdeal_iff N _).1 hmem m (MvPolynomial.mem_support_iff.2 h)
  omega

def expNorm (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (size2 γ)

theorem dim_mk3 (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  simp [size2, mk]

theorem expNorm_mk (x : ℝ) (k : ℤ) :
    expNorm (mk x k) = Real.exp x := by
  rw [expNorm, if_neg (mk_ne_zero2 x k), dim_mk3]

theorem expNorm_monotone : Monotone expNorm := by
  intro a b h
  by_cases ha : a = 0
  · rw [expNorm, if_pos ha]
    unfold expNorm
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le')
  have h' : mk (size2 a) (-secondaryOrder a) ≤ mk (size2 b) (-secondaryOrder b) := by rwa [← eq_mk_dim_neg_order4 ha, ← eq_mk_dim_neg_order4 hb]
  rw [eq_mk_dim_neg_order4 ha, eq_mk_dim_neg_order4 hb, expNorm_mk, expNorm_mk]
  rw [mk_le_mk_iff5] at h'
  rcases h' with h' | ⟨h', -⟩
  · exact Real.exp_le_exp.mpr h'.le
  · exact Real.exp_le_exp.mpr h'.le

theorem expNorm_mul (a b : Γ) :
    expNorm (a * b) = expNorm a * expNorm b := by
  by_cases ha : a = 0
  · simp [expNorm, ha]
  by_cases hb : b = 0
  · simp [expNorm, hb]
  rw [eq_mk_dim_neg_order4 ha, eq_mk_dim_neg_order4 hb, mk_mul_mk2, expNorm_mk, expNorm_mk,
    expNorm_mk, Real.exp_add]

theorem expNorm_pow (a : Γ) (n : ℕ) :
    expNorm (a ^ n) = expNorm a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Γ) = mk 0 0 from rfl, expNorm_mk,
      Real.exp_zero]
  | succ n ih => rw [pow_succ, pow_succ, expNorm_mul, ih]

theorem expNorm_div (a b : Γ) (hb : b ≠ 0) :
    expNorm (a / b) = expNorm a / expNorm b := by
  have hpos : 0 < expNorm b := by
    rw [expNorm, if_neg hb]; exact Real.exp_pos _
  rw [eq_div_iff hpos.ne', ← expNorm_mul, div_mul_cancel₀ a hb]

theorem valuation_expNorm_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    expNorm (v (algebraMap (PadicAlgCl p) F t)) = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, expNorm]
  have h0 : v (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [expNorm, if_neg h0, hn, Real.exp_log (norm_pos_iff.mpr ht)]

theorem valuation_expNorm_eval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) {ρ : PadicAlgCl p}
    (hρ : AdmissibleRadius c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖exponentDifferenceCoeff c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have hRhoNe12 : ρ ≠ 0 := hρ.2.1
  have hNormRatioLt : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hRhoNormPos : 0 < ‖ρ‖ := norm_pos_iff.mpr hRhoNe12
  have hRhoNeZero10 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hRhoNe12
  have hRhoValNe : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hRhoNeZero10
  have hValZEq : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.ultrametric2 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq hRhoValNe).mp h1
  have hZNe6 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hValZEq
    exact hRhoValNe hValZEq.symm
  have hzValNe : H.v 0 ρ z ≠ 0 := by rw [hValZEq]; exact hRhoValNe
  have hExpNormZ : expNorm (H.v 0 ρ z) = ‖ρ‖ := by
    rw [hValZEq, valuation_expNorm_bound _ (H.norm 0 ρ)]
  have hExpNormDiv : expNorm (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, expNorm_div _ _ hzValNe, valuation_expNorm_bound _ (H.norm 0 ρ), hExpNormZ]
  have hNormMax2 := expNorm_monotone h
  rw [expNorm_monotone.map_max, expNorm_pow, expNorm_monotone.map_max,
    valuation_expNorm_bound _ (H.norm 0 ρ), hExpNormZ, hExpNormDiv] at hNormMax2
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have hPCoeff : P.coeff n = exponentDifferenceCoeff c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [exponentDifferenceCoeff, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [mul_assoc, ← pow_add]
      congr 2
      have := hM1 m hm.1
      have := hm.2
      omega
  have hP : aeval z P =
      z ^ M * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := hG m hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM1 m hm)
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [hr, show m 1 + r + m 0 - m 1 = r + m 0 by omega]
    have hzPowNe : z ^ m 1 ≠ 0 := pow_ne_zero _ hZNe6
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hRhoNormPos.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := gaussValuation_mul 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← valuation_aeval_le_one5 H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := expNorm_monotone hle
    rw [expNorm_mk, expNorm_mul, expNorm_pow, hExpNormZ,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos hRhoNormPos n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hNormMax2 (pow_nonneg hRhoNormPos.le _))
  have hM : ‖exponentDifferenceCoeff c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [hPCoeff, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hRhoNormPos M)
  calc ‖exponentDifferenceCoeff c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem scaledPoly_eval {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    exponentDifferenceCoeff c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold exponentDifferenceCoeff
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m hmFilter hm
  have hk := (Finset.mem_filter.mp hmFilter).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem scaledPoly_seq_tendsto {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖exponentDifferenceCoeff c (G N') k - exponentDifferenceCoeff c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [scaledPoly_eval c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    scaledPoly_eval c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply norm_finset_sum_le_sup _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have hmProp := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases hSupportBound13 : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN hSupportBound13, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (norm_add_le_max2 _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem scaledPoly_norm_le {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcPowPos : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨expJ, hj0⟩ := exists_pow_lt_of_lt_one hcPowPos hq'
  have hj : max q 0 ^ (expJ + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < expJ + 2 by omega)
  have hxn : ‖x‖ ^ (expJ + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := expJ + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show expJ + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (expJ + 2)
    rw [← pow_mul, mul_comm, pow_mul, hxn] at h'
    linarith
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨x, hcx, hx1, ?_⟩
    unfold wt
    rw [if_pos hk, show k.toNat = k.natAbs by omega]
    exact hw
  · refine ⟨c / x, ?_, ?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hx0]
      nlinarith
    · rw [norm_div, div_lt_one hx0]
      exact hcx
    · unfold wt
      rw [if_neg (not_le.mpr hk), norm_div, div_div_cancel₀ hc0.ne',
        show (-k).toNat = k.natAbs by omega]
      exact hw

theorem scaledPoly_bound_const {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖exponentDifferenceCoeff c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖exponentDifferenceCoeff c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have hCNonneg : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hCNonneg hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have hPaddedNormPos : 0 < ‖exponentDifferenceCoeff c (G (M + 2 * t)) k‖ := hCNonneg.trans hcon
  obtain ⟨ρ, hRhoNormLt, hRhoPos3, hw⟩ :=
    scaledPoly_norm_le c hc hc1 k (q := ‖C‖ / ‖exponentDifferenceCoeff c (G (M + 2 * t)) k‖)
      ((div_lt_one hPaddedNormPos).mpr hcon)
  have hRhoNe12 : 0 < ‖ρ‖ := hc0.trans hRhoNormLt
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt hRhoPos3 ((div_lt_one hRhoNe12).mpr hRhoNormLt)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hCNonneg hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖exponentDifferenceCoeff c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ hRhoNormLt hRhoPos3 k).trans (max_le le_rfl hrN)
  have hd := scaledPoly_seq_tendsto c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖exponentDifferenceCoeff c (G (M + 2 * t)) k‖ ≤ ‖exponentDifferenceCoeff c (G (M + 2 * t + n)) k‖ := by
    have e : exponentDifferenceCoeff c (G (M + 2 * t)) k = exponentDifferenceCoeff c (G (M + 2 * t + n)) k +
        -(exponentDifferenceCoeff c (G (M + 2 * t + n)) k - exponentDifferenceCoeff c (G (M + 2 * t)) k) := by ring
    have h := norm_add_le_max2 (exponentDifferenceCoeff c (G (M + 2 * t + n)) k)
      (-(exponentDifferenceCoeff c (G (M + 2 * t + n)) k - exponentDifferenceCoeff c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ hPaddedNormPos).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem pow_mul_div_pow_eq {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (c / z) ^ b = c ^ min a b *
      (if 0 ≤ (a : ℤ) - b then z ^ ((a : ℤ) - b).toNat else (c / z) ^ (-((a : ℤ) - b)).toNat) := by
  have e : z * (c / z) = c := by field_simp
  rcases le_or_gt b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (0 : ℤ) ≤ ((b + d : ℕ) : ℤ) - b := by push_cast; omega
    have h2 : (((b + d : ℕ) : ℤ) - b).toNat = d := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_right (by omega), pow_add, mul_comm (z ^ b) (z ^ d), mul_assoc,
      ← mul_pow, e, mul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ¬ (0 : ℤ) ≤ (a : ℤ) - ((a + d + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (-((a : ℤ) - ((a + d + 1 : ℕ) : ℤ))).toNat = d + 1 := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_left (by omega), add_assoc, pow_add, ← mul_assoc, ← mul_pow, e]

theorem eval_finset_sum_eq {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem valuation_scaledPoly_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (exponentDifferenceCoeff c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have hFilterBound : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.monomial m (G.coeff m)) =
      algebraMap (PadicAlgCl p) F (G.coeff m * c ^ min (m 0) (m 1)) *
        (if 0 ≤ (m 0 : ℤ) - m 1 then z ^ ((m 0 : ℤ) - m 1).toNat
          else (algebraMap (PadicAlgCl p) F c / z) ^ (-((m 0 : ℤ) - m 1)).toNat) := by
    intro m hm
    have h2 : m 2 = 0 := hG m (Finset.mem_filter.mp hm).1
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [pow_mul_div_pow_eq _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl hFilterBound]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M))
    (t := Finset.Icc (-(M : ℤ)) M) (g := fun m => (m 0 : ℤ) - m 1)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ M := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [Finset.filter_filter]
    have hs : G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M ∧ (m 0 : ℤ) - m 1 = k) =
        G.support.filter (fun m => (m 0 : ℤ) - m 1 = k) := by
      refine Finset.filter_congr fun m _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hk', h⟩
    rw [hs, exponentDifferenceCoeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem valuation_scaledPoly_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖exponentDifferenceCoeff c G k‖ ≤ ‖C‖) :
    ∃ truncPoly : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, truncPoly.coeff m = 0 ∨ truncPoly.coeff m = G.coeff m) ∧
      (∀ m ∈ truncPoly.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - truncPoly) / algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [eval_finset_sum_eq]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, eval_finset_sum_eq] at hm
    split_ifs at hm with h
    · have h' := (Finset.mem_filter.mp h).2
      rw [abs_le] at h'
      omega
    · exact absurd rfl hm
  · have hsplit : G - ∑ n ∈ t, MvPolynomial.monomial n (G.coeff n) =
        ∑ n ∈ s, MvPolynomial.monomial n (G.coeff n) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [G.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, valuation_scaledPoly_le z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (exponentDifferenceCoeff c G k / C) with hL
    refine ⟨L, 1, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hL, MvPolynomial.coeff_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
      rw [MvPolynomial.coeff_monomial]
      have hk' := hb k (abs_le.mpr (Finset.mem_Icc.mp hk))
      split_ifs <;> first
        | (rw [norm_div, div_le_one (norm_pos_iff.mpr hC)]; exact hk')
        | simp
    · intro m
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
    · rw [map_one, div_one, hL, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero]
        ring
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring

theorem subring_closure_bounded {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_add_le_max2 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def boundedSubalgebraValuation {p : ℕ} [Fact p.Prime] (baseRing3 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ baseRing3, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) baseRing3) where
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : baseRing3) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, Subalgebra.coe_add] at *
    exact (norm_add_le_max2 _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb

theorem boundedSubalgebraValuation_apply {p : ℕ} [Fact p.Prime] {baseRing3 : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ baseRing3, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) baseRing3} :
    Q ∈ boundedSubalgebraValuation baseRing3 h ↔
      ‖((MvPolynomial.constantCoeff Q : baseRing3) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem boundedSubalgebraValuation_le_one {p : ℕ} [Fact p.Prime] (baseRing3 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ baseRing3, ‖x‖ ≤ 1) : (boundedSubalgebraValuation baseRing3 h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, boundedSubalgebraValuation_apply]
    simp
  · rw [boundedSubalgebraValuation_apply, boundedSubalgebraValuation_apply]
    rw [boundedSubalgebraValuation_apply, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push_neg at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def preimageSubring {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (hClosed34 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L where
  carrier := {x | f x / C ∈ T}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, add_div] at *
    exact (hClosed34 _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (hClosed34 _ (hf a) _ hb).1

theorem mem_preimageSubring {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {hClosed34 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ preimageSubring f T h0 hClosed34 hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem krull_prime_pow_inf {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (I : Ideal R) (hI : I ≤ P) (J : Ideal (Localization.AtPrime P)) (a : R)
    (h : ∀ M : ℕ, ∃ b t : R, b ∉ P ∧ t ∈ I ^ M ∧
      algebraMap R (Localization.AtPrime P) (a * b - t) ∈ J) :
    algebraMap R (Localization.AtPrime P) a ∈ J := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime P) (Localization.AtPrime P ⧸ J) :=
    Module.Finite.quotient _ J
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    (M := Localization.AtPrime P ⧸ J) (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) a) :
      Localization.AtPrime P ⧸ J) ∈
        ⨅ i, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ i •
          (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨b, t, hb, ht, hRelEq⟩ := h M
    rw [map_sub, map_mul] at hRelEq
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P)
      (⟨b, hb⟩ : P.primeCompl)
    have e : algebraMap R (Localization.AtPrime P) a =
        (algebraMap R (Localization.AtPrime P) a * algebraMap R (Localization.AtPrime P) b -
          algebraMap R (Localization.AtPrime P) t) * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
            Localization.AtPrime P) + algebraMap R (Localization.AtPrime P) t *
              ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [sub_mul, sub_add_cancel, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have ht' : algebraMap R (Localization.AtPrime P) t ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
      have hle : Ideal.map (algebraMap R (Localization.AtPrime P)) (I ^ M) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hI hx)) M
      exact hle (Ideal.mem_map_of_mem _ ht)
    rw [e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr
      (J.mul_mem_right _ hRelEq), zero_add]
    have e2 : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) t *
        ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) :
          Localization.AtPrime P ⧸ J) = (algebraMap R (Localization.AtPrime P) t *
            ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) •
              Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ht') Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

theorem mem_degreeIdeal_of_coeff {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
    (ht : ∀ m ∈ t.support, M ≤ m 0 + m 1) :
    t ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) R)) ^ M := by
  rw [t.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hIndexEq23 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at hIndexEq23
  have hle : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) ≤ m := by
    rw [Finsupp.le_def]
    intro i
    fin_cases i <;> simp
  have e : MvPolynomial.monomial m (t.coeff m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.monomial (m - (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)))
          (t.coeff m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      add_tsub_cancel_of_le hle]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) hIndexEq23)


theorem valuation_main_relation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hClosed34 : ∀ x ∈ compare_of_coordinate_dependence z c η, ∀ y ∈ compare_of_coordinate_dependence z c η, x * y ∈ compare_of_coordinate_dependence z c η ∧ x + y ∈ compare_of_coordinate_dependence z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ compare_of_coordinate_dependence z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z c η := by
  classical
  have hZeroMem10 : (0 : F) ∈ compare_of_coordinate_dependence z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact hZeroMem10
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  obtain ⟨baseRing3, hSubalgSpec, hft⟩ : ∃ baseRing3 : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ baseRing3) ∧ Algebra.FiniteType ℤ baseRing3 := by
    refine ⟨Algebra.adjoin ℤ S, fun x => ?_, (Subalgebra.fg_iff_finiteType _).mp ?_⟩
    · constructor
      · intro hx
        exact (Subring.closure_le (t := (Algebra.adjoin ℤ S).toSubring)).mpr
          Algebra.subset_adjoin hx
      · intro hx
        exact (Algebra.adjoin_le (S := subalgebraOfSubring (Subring.closure S))
          Subring.subset_closure) hx
    · rw [← hS.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
  haveI : IsNoetherianRing baseRing3 := Algebra.FiniteType.isNoetherianRing ℤ baseRing3
  have hint : ∀ x ∈ baseRing3, ‖x‖ ≤ 1 := fun x hx =>
    subring_closure_bounded hS1 x ((hSubalgSpec x).mpr hx)
  haveI hP := boundedSubalgebraValuation_le_one baseRing3 hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) baseRing3, MvPolynomial.map baseRing3.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := baseRing3.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (hSubalgSpec _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) baseRing3 →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map baseRing3.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map baseRing3.val.toRingHom), fun Q => rfl⟩
  have hCoeffNormLe3 : ∀ (Q : MvPolynomial (Fin 3) baseRing3) m,
      (MvPolynomial.map baseRing3.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have hCoeffMemClosure : ∀ (Q : MvPolynomial (Fin 3) baseRing3) m,
      (MvPolynomial.map baseRing3.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [hCoeffNormLe3]
    exact (hSubalgSpec _).mpr (Q.coeff m).2
  have hCoeffNormLe : ∀ (Q : MvPolynomial (Fin 3) baseRing3) m,
      ‖(MvPolynomial.map baseRing3.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [hCoeffNormLe3]
    exact hint _ (Q.coeff m).2
  have hNonzero : ∀ Q ∉ boundedSubalgebraValuation baseRing3 hint,
      ‖(MvPolynomial.map baseRing3.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [boundedSubalgebraValuation_apply, not_lt] at hQ
    rw [hCoeffNormLe3]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (boundedSubalgebraValuation baseRing3 hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (hCoeffMemClosure _) (hNonzero _ y.2)
  obtain ⟨f, hf, hSubClosed⟩ : ∃ f : Localization.AtPrime (boundedSubalgebraValuation baseRing3 hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ compare_of_coordinate_dependence z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (boundedSubalgebraValuation baseRing3 hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (boundedSubalgebraValuation baseRing3 hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, hCoeffNormLe a, hCoeffNormLe s, hNonzero _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) baseRing3)) ≤ boundedSubalgebraValuation baseRing3 hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [boundedSubalgebraValuation_apply]
  have key := krull_prime_pow_inf (boundedSubalgebraValuation baseRing3 hint) _ hI
    (preimageSubring f (compare_of_coordinate_dependence z c η) hZeroMem10 hClosed34 hSubClosed (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [mem_preimageSubring, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, hqSpec, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have htMemSpan : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) baseRing3)) ^ M := by
      apply mem_degreeIdeal_of_coeff
      intro m hm
      apply hqSpec
      rw [MvPolynomial.mem_support_iff, hCoeffNormLe3]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, htMemSpan, ?_⟩
    · rw [boundedSubalgebraValuation_apply, not_lt]
      rw [hCoeffNormLe3] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          preimageSubring f (compare_of_coordinate_dependence z c η) hZeroMem10 hClosed34 hSubClosed (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [mem_preimageSubring, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end basic_bound_assembly

theorem basic_bound_assembly {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : IsIntegralAnnulusPresentation z c η Φ)
    (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η) {n : F} (hn : n ∈ compare_of_coordinate_dependence z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A, B, hAInt, hBi, hB0, rfl⟩ := hn
  obtain ⟨hRhoLtOne, hRhoNe12⟩ := basic_bound_assembly.exists_pow_norm_lt hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have hValDenomOne : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (basic_bound_assembly.valuation_weighted_contra H hF hρ B hBi).2.1 hB0
  have hEvalNeZero43 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := hValDenomOne hRhoLtOne hRhoNe12
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hCNeZero3 : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  have hPlaceLe3 : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, hValDenomOne ρ hρ, mul_one]
    exact hWitness 0 ρ hρ
  have hClosed34 : ∀ x ∈ compare_of_coordinate_dependence z c η, ∀ y ∈ compare_of_coordinate_dependence z c η, x * y ∈ compare_of_coordinate_dependence z c η ∧ x + y ∈ compare_of_coordinate_dependence z c η :=
    fun x hx y hy => basic_bound_assembly.valuation_weighted_term_le hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hCoeffOne : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices hQuotMem : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ compare_of_coordinate_dependence z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ compare_of_coordinate_dependence z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (hClosed34 _ hQuotMem _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, hTPos32, hT0Spec⟩ := basic_bound_assembly.specializedPoly_has_root Φ hE.int hE.zero hE.one
  obtain ⟨S0, hSBase, hS0Mem, e, heMem, heI, heX, he0, heAux17, heSpec5⟩ :=
    basic_bound_assembly.twoParamEval_root_norm Φ hE.int hE.one t0 hTPos32 hT0Spec
  obtain ⟨S, hSDef16⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have hSFinite : S.Finite := by
    rw [hSDef16]
    exact (hSBase.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [hSDef16] at hs
    rcases hs with (hs | hs) | hs
    · exact hS0Mem s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hAInt m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have hCoeffMem75 : ∀ m, A.coeff m ∈ Subring.closure S :=
    basic_bound_assembly.coeffs_mem_closure A S (fun x hx => by rw [hSDef16]; exact Or.inl (Or.inr hx))
  have hPhiCoeffMem : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    basic_bound_assembly.coeffs_mem_closure Φ S (fun x hx => by rw [hSDef16]; exact Or.inr hx)
  have heCoeffMem : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [hSDef16]; exact Or.inl (Or.inl hx)) (heMem N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => basic_bound_assembly.subring_closure_norm_le_one hS1 hx
  choose factorPoly hFactorCoeffMem hBindCoeffMem hFactorEq14 hPhiBound14 hFactorRel using fun N =>
    basic_bound_assembly.coeff_mul_mem_subring2 (Subring.closure S) Φ (e N) hPhiCoeffMem (heCoeffMem N)
  choose quotPoly hCoeffBound31 hCoeffMem76 hPolyIdentity hLargeQPrime hMemA using fun N =>
    basic_bound_assembly.coeff_mul_mem_subring2 (Subring.closure S) A (e N) hCoeffMem75 (heCoeffMem N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have hOneSubCoeffNorm : ∀ N, ‖(1 - factorPoly N).coeff 0‖ = 1 := by
    intro N
    have h := hFactorRel N hE.int (heI N) (he0 N)
    have hs : ‖(factorPoly N).coeff 0‖ < 1 := by
      have := norm_add_le_max2 (p := p) ((factorPoly N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_one]
    exact basic_bound_assembly.norm_one_sub_eq_one hs
  have hOneSubCoeffMem : ∀ N m, (1 - factorPoly N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (hFactorCoeffMem N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hEvalErrorMul : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (hFactorEq14 N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have hResidualSupport : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (heSpec5 N m (by omega))
  have hResidualCoeffMem : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (hBindCoeffMem N m) (heCoeffMem N m)
  have hBindVal : ∀ N ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := basic_bound_assembly.valuation_weighted_contra H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N)) = 1 := (hB _ (fun m => ub _ (hOneSubCoeffMem N m))).2.1 (hOneSubCoeffNorm N)
    have hBNBound := (hB _ (fun m => ub _ (hResidualCoeffMem N m))).2.2 N (hResidualSupport N)
    have vS := (hB _ (fun m => ub _ (hCoeffBound31 N m))).1
    have hDiffValEq : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← hEvalErrorMul N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (hPlaceLe3 ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (hPolyIdentity N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have hAevalBind : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (quotPoly N) := by
      linear_combination -hA'
    rw [hAevalBind]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, hDiffValEq]
    exact (mul_le_of_le_one_right' vS).trans hBNBound
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖basic_bound_assembly.exponentDifferenceCoeff c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * basic_bound_assembly.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : AdmissibleRadius c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact basic_bound_assembly.valuation_expNorm_eval H hρ _ (hLargeQPrime N (heX N)) η C N (hBindVal N ρ hρ)
  have hCoeffNormLe3 := basic_bound_assembly.scaledPoly_bound_const c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (hCoeffMem76 N m)) (basic_bound_assembly.mvPoly_approx_limit A e heAux17) hb
  refine basic_bound_assembly.valuation_main_relation_bound z η c S hSFinite hS1 hClosed34 ?_ A hCoeffMem75 C ?_
  · intro B' hB' hB1_2 h0
    have := (basic_bound_assembly.valuation_weighted_contra H hF hRhoNe12 B' (fun m => ub _ (hB' m))).2.1 hB1_2
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := hCoeffNormLe3 M
    obtain ⟨truncPoly, hScaledEq, hScaledLe, hlo⟩ :=
      basic_bound_assembly.valuation_scaledPoly_eq z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (hLargeQPrime N (heX N)) M hk
    have hOneSubMem : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N) ∈ compare_of_coordinate_dependence z c η :=
      ⟨1 - factorPoly N, 1, fun m => ub _ (hOneSubCoeffMem N m), one_le, hCoeffOne, by rw [map_one, div_one]⟩
    refine ⟨1 - factorPoly N, truncPoly * (1 - factorPoly N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * quotPoly N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - truncPoly) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N),
      (hClosed34 _ hlo _ hOneSubMem).1, hOneSubCoeffMem N, ?_, hOneSubCoeffNorm N, ?_, ?_⟩
    · intro m
      rw [MvPolynomial.coeff_add]
      refine add_mem (basic_bound_assembly.coeff_mul_mem_subring3 _ _ _ ?_ (hOneSubCoeffMem N) m)
        (basic_bound_assembly.coeff_mul_mem_subring3 _ _ _ (hResidualCoeffMem N) (hCoeffBound31 N) m)
      intro m'
      rcases hScaledEq m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact hCoeffMem76 N m'
    · refine basic_bound_assembly.le_exponent_sum_of_mem_add_support M _ _ (basic_bound_assembly.le_exponent_sum_of_mem_mul_support M _ _ fun m hm => (hScaledLe m hm).le)
        (basic_bound_assembly.le_exponent_sum_of_mem_mul_support M _ _ fun m hm => ?_)
      exact hMN.trans (hResidualSupport N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (hPolyIdentity N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - truncPoly) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] truncPoly) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - factorPoly N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (quotPoly N)) * hEvalErrorMul N

theorem mem_of_frame_valuation_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c)
    (hF : H.IsAdapted3 η) (x : F) (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, InOpenDiscOrAnnulus c a → H.u a x ≤ 1) : x ∈ compare_of_coordinate_dependence z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have hProdNormLt : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := evalTriple_ne_zero hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hWitness hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact valuation_p_ne_zero hE H hF hn hC hWitness
    · exact basic_bound_assembly hc hE H hF hn hC hWitness
  | cons α s ih =>
    have hα : InOpenDiscOrAnnulus c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, InOpenDiscOrAnnulus c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := valuation_algebraMap_le_of_norm H hα
    have hle : ∀ t : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · exact (h1 t ht).le
    have hzb : ∀ β : PadicAlgCl p, H.u α (z - algebraMap (PadicAlgCl p) F β) ≤ 1 := by
      intro β
      have e : z - algebraMap (PadicAlgCl p) F β =
          (z - algebraMap (PadicAlgCl p) F α) + algebraMap (PadicAlgCl p) F (α - β) := by
        rw [map_sub]; ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le (hle _))
    have hListProdLe : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set linProd := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with hPBound
    have hCNeZero3 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← hPBound] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * linProd)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * linProd)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero hCNeZero3 (mul_ne_zero (hz α) (hProdNormLt s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α linProd) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact hListProdLe s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := valuation_relation_eq hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * linProd) := by
      have heMapNe : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← hPBound, map_mul]
      field_simp [hz α, hProdNormLt s, hCNeZero3, heMapNe]
    rw [heq] at hWitness hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' hWitness hu

end basic_bound_of_frame

theorem basic_bound_of_frame : BasicBoundFromAdmissibleFrame := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, hWitness, hu⟩ := basic_bound_of_frame.valuation_algebraMap_eq_of_norm_eq hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, basic_bound_of_frame.mem_of_frame_valuation_bounds hE H hF _ (fun a ρ h => (hWitness a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact basic_bound_of_frame.mem_of_frame_valuation_bounds hE H hF _ (fun a ρ h => by rw [map_inv₀, hWitness a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem ratFunc_valuation_deriv_bound {p : ℕ} [Fact p.Prime] (φ : Valuation (PadicRatFunc p) Γ) (δ0 : PadicRatFunc p → PadicRatFunc p)
    (hδ : IsApproximateDerivation2 p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem extend_deriv_valuation_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : PadicRatFunc p →+* F) (E : (PadicRatFunc p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ boundedDerivProp (w.comap j) 1 E := by
  have h := boundedDeriv_add (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem extend_deriv_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : PadicRatFunc p →+* F) (δ0 : PadicRatFunc p → PadicRatFunc p) (hδ : IsApproximateDerivation2 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (PadicRatFunc p)[X], w (E.eval₂ j η) ≤ boundedDerivProp (w.comap j) 1 E) ∧
    (∀ E G : (PadicRatFunc p)[X], boundedDerivProp (w.comap j) 1 (E - G) ≤
      max (boundedDerivProp (w.comap j) 1 E) (boundedDerivProp (w.comap j) 1 G)) ∧
    ∀ E G : (PadicRatFunc p)[X], w (polynomialChainRuleValue j δ0 η s (E + G) - polynomialChainRuleValue j δ0 η s E - polynomialChainRuleValue j δ0 η s G) ≤
      w (p : F) * max (boundedDerivProp (w.comap j) 1 E) (boundedDerivProp (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := ratFunc_valuation_deriv_bound _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := extend_deriv_valuation_le w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (boundedDeriv_add _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (boundedDeriv_add _ 1 E n).trans (le_max_left _ _)
  · unfold polynomialChainRuleValue
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (PadicRatFunc p)[X], P.support ⊆ E.support ∪ G.support →
        P.sum (fun n e => j (δ0 e) * η ^ n) =
          ∑ n ∈ E.support ∪ G.support, j (δ0 (P.coeff n)) * η ^ n := fun P hP =>
      sum_eq_of_subset _ (fun n => by rw [h0, map_zero, zero_mul]) hP
    rw [hs _ support_add, hs E Finset.subset_union_left, hs G Finset.subset_union_right]
    have e : (∑ n ∈ E.support ∪ G.support, j (δ0 ((E + G).coeff n)) * η ^ n) +
          ((derivative E).eval₂ j η + (derivative G).eval₂ j η) * s -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (E.coeff n)) * η ^ n) +
          (derivative E).eval₂ j η * s) -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (G.coeff n)) * η ^ n) +
          (derivative G).eval₂ j η * s) =
        ∑ n ∈ E.support ∪ G.support,
          j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n)) * η ^ n := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    have hA := hδ.add (E.coeff n) (G.coeff n)
    simp only [Valuation.comap_apply, map_natCast, ← coeff_add] at hA
    calc w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * w η ^ n
        ≤ w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) := mul_one _
      _ ≤ w (p : F) * max (w (j (E.coeff n))) (w (j (G.coeff n))) := hA
      _ ≤ _ := mul_le_mul' le_rfl
          (max_le_max (extend_deriv_valuation_le w j E n) (extend_deriv_valuation_le w j G n))

theorem derivBound_sum {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsApproximateDerivation2 p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem derivBound_pow {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsApproximateDerivation2 p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [derivBound_sum hδ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : φ (∑ x ∈ t, f x) ≤ M :=
      φ.map_sum_le fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have e : δ (f a + ∑ x ∈ t, f x) - (δ (f a) + ∑ x ∈ t, δ (f x)) =
        (δ (f a + ∑ x ∈ t, f x) - δ (f a) - δ (∑ x ∈ t, f x)) +
        (δ (∑ x ∈ t, f x) - ∑ x ∈ t, δ (f x)) := by ring
    rw [e]
    refine (φ.map_add _ _).trans (max_le ((hδ.add _ _).trans ?_)
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    exact mul_le_mul_right (max_le (hf a (Finset.mem_insert_self a t)) hS) _

theorem mapCoeffs_derivative_coeff {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem partialX_eval_formula {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem valuation_partialX_le {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem partialX_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : PadicRatFunc p →+* F) (δ0 : PadicRatFunc p → PadicRatFunc p) (hδ : IsApproximateDerivation2 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (PadicRatFunc p)[X]) :
    w (polynomialChainRuleValue j δ0 η s (E * G) - E.eval₂ j η * polynomialChainRuleValue j δ0 η s G - G.eval₂ j η * polynomialChainRuleValue j δ0 η s E) ≤
      w (p : F) * (boundedDerivProp (w.comap j) 1 E * boundedDerivProp (w.comap j) 1 G) := by
  have h0 := derivBound_sum hδ
  have hp : (w.comap j) (p : PadicRatFunc p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ boundedDerivProp (w.comap j) 1 E := fun i => by
    simpa using boundedDeriv_add (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ boundedDerivProp (w.comap j) 1 G := fun i => by
    simpa using boundedDeriv_add (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      boundedDerivProp (w.comap j) 1 E * boundedDerivProp (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : polynomialChainRuleValue j δ0 η s (E * G) - E.eval₂ j η * polynomialChainRuleValue j δ0 η s G -
      G.eval₂ j η * polynomialChainRuleValue j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold polynomialChainRuleValue
    rw [← partialX_eval_formula j δ0 η (E * G), ← partialX_eval_formula j δ0 η E,
      ← partialX_eval_formula j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine valuation_partialX_le w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    mapCoeffs_derivative_coeff δ0 h0, ← hp]
  simp only [mapCoeffs_derivative_coeff δ0 h0]
  rw [Polynomial.coeff_mul]
  show (w.comap j) _ ≤ _
  have e : δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * δ0 (G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1) * G.coeff x.2 =
      (δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1 * G.coeff x.2)) +
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (δ0 (E.coeff x.1 * G.coeff x.2) -
        E.coeff x.1 * δ0 (G.coeff x.2) - δ0 (E.coeff x.1) * G.coeff x.2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((w.comap j).map_add _ _).trans (max_le ?_ ?_)
  · exact derivBound_pow hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem norm_finset_sum_le_max {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (norm_add_le_max2 _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem ratFuncSubst_eval {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (PadicRatFunc p)) =
      C (RatFunc.X ^ N) * specializeReciprocalCoordinates c A := by
  conv_rhs => rw [specializeReciprocalCoordinates, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : PadicRatFunc p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (PadicRatFunc p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (PadicRatFunc p) c / RatFunc.X) ^ m 1)) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C,
      hd, Nat.add_sub_cancel_left, map_mul, map_pow, div_pow]
    field_simp
    ring
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, key,
    Polynomial.algebraMap_apply]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
  ring

theorem ratFuncSubst_ne_zero {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - specializeReciprocalCoordinates c Φ : (PadicRatFunc p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, hTPos32, htNormLt, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
    by_cases hc : c = 0
    · obtain ⟨t, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
      exact ⟨t, h1, h2, by rw [hc, norm_zero]; positivity⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
      have h2 : ‖t‖ ^ 2 = ‖c‖ := by rw [← norm_pow, ht]
      refine ⟨t, ?_, ?_, h2.ge⟩
      · rw [norm_pos_iff]
        rintro rfl
        exact hc (by rw [← ht]; ring)
      · by_contra hh
        push Not at hh
        nlinarith [norm_nonneg t]
  set N := Φ.support.sup (fun m => m 1) with hNSpec
  have hSumEqX : specializeReciprocalCoordinates c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := ratFuncSubst_eval c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [hSumEqX] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (PadicRatFunc p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have hEvalEq85 := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at hEvalEq85
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← hEvalEq85]
    refine norm_finset_sum_le_max _ _ (pow_pos hTPos32 N) (fun m hm => ?_)
    split_ifs with h1
    · have hN : m 1 ≤ N := Finset.le_sup (f := fun m => m 1) hm
      have hb : ‖Φ.coeff m * c ^ m 1 * t ^ (m 0 + (N - m 1))‖ ≤
          ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖c‖ ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1))
            ≤ (‖t‖ ^ 2) ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1)) := by gcongr
          _ = ‖t‖ ^ (N + (m 0 + m 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      refine lt_of_le_of_lt hb ?_
      by_cases hIndexEq23 : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [hIndexEq23, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos hTPos32 N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) htNormLt.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos hTPos32 N) htNormLt
    · simpa using pow_pos hTPos32 N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem generator_minpoly_root {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (specializeReciprocalCoordinates c A).map (ratFuncEvalHom hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : ratFuncEvalHom hz (RatFunc.X : PadicRatFunc p) = z := by
    rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap_eq]
    simp
  have h1 : (specializeReciprocalCoordinates c A).map (ratFuncEvalHom hz).toRingHom = Polynomial.mapAlgHom (ratFuncEvalHom hz) (specializeReciprocalCoordinates c A) := rfl
  rw [h1, specializeReciprocalCoordinates, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : ratFuncEvalHom hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (ratFuncEvalHom hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem generator_valuation_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, X] A).eval η = MvPolynomial.aeval ![z, w, η] A := by
  have h1 : (MvPolynomial.aeval ![C z, C w, X] A).eval η =
      ((Polynomial.aeval η).restrictScalars (PadicAlgCl p))
        (MvPolynomial.aeval ![C z, C w, X] A) := by
    simp [Polynomial.coe_aeval_eq_eval]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  fin_cases i <;> simp

theorem generator_deriv_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : PadicRatFunc p) :
    ratFuncEvalHom hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [ratFuncEvalHom, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem generator_relation_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : IsIntegralAnnulusPresentation z c η Φ) :
    0 < (X - specializeReciprocalCoordinates c Φ).natDegree ∧ ∀ E : (PadicRatFunc p)[X],
      E.eval₂ (ratFuncEvalHom hE.free).toRingHom η = 0 → (X - specializeReciprocalCoordinates c Φ) ∣ E := by
  have hm0 : (X - specializeReciprocalCoordinates c Φ : (PadicRatFunc p)[X]) ≠ 0 := ratFuncSubst_ne_zero hE.thin hE.int hE.one
  have hMapEq12 : (X - specializeReciprocalCoordinates c Φ).map (ratFuncEvalHom hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, generator_minpoly_root]
  have hEtaEq10 : (X - specializeReciprocalCoordinates c Φ).eval₂ (ratFuncEvalHom hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, hMapEq12, eval_sub, eval_X, generator_valuation_eq]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ hEtaEq10
    (fun x hx => (map_eq_zero _).mp hx), fun E hEZero7 => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let embedHom : PadicRatFunc p →+* L := (ratFuncEvalHom hE.free).toRingHom.codRestrict L (generator_deriv_eq hE.free)
  have hcomp : (algebraMap L F).comp embedHom = (ratFuncEvalHom hE.free).toRingHom := by
    ext r
    rfl
  have hEvalEq85 : ∀ Q : (PadicRatFunc p)[X], aeval η (Q.map embedHom) = Q.eval₂ (ratFuncEvalHom hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have hMapNe : (X - specializeReciprocalCoordinates c Φ).map embedHom ≠ 0 := Polynomial.map_ne_zero hm0
  have hDegLe127 : ((X - specializeReciprocalCoordinates c Φ).map embedHom).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (ratFuncEvalHom hE.free).toRingHom), hMapEq12]
    exact hE.least
  have hu : ((X - specializeReciprocalCoordinates c Φ).map embedHom).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr hMapNe)
  have hMonic : ((X - specializeReciprocalCoordinates c Φ).map embedHom * C ((X - specializeReciprocalCoordinates c Φ).map embedHom).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv hMapNe
  have hAevalZero : aeval η ((X - specializeReciprocalCoordinates c Φ).map embedHom * C ((X - specializeReciprocalCoordinates c Φ).map embedHom).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hEvalEq85, hEtaEq10, zero_mul]
  have hint : IsIntegral L η := ⟨_, hMonic, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hMonic
    (minpoly.dvd L η hAevalZero) (by rw [natDegree_mul_C hu, hDegLe127, hfr])
  have hdvd : (X - specializeReciprocalCoordinates c Φ).map embedHom ∣ E.map embedHom := by
    have h2 : minpoly L η ∣ E.map embedHom := minpoly.dvd L η (by rw [hEvalEq85]; exact hEZero7)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' embedHom).mp hdvd

theorem mk_zero_zero4 : mk 0 0 = 1 := rfl

theorem algebraMap_valuation_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [valuation_algebra_map_eq_mk2 v hr hn ht, ← mk_zero_zero4]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mk_le_mk_iff5]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [mk_le_mk_iff5] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem algebraMap_valuation_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (hNormLt18 : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hNormLt18
    exact absurd hNormLt18 (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (valuation_algebra_map_eq_mk2 v hr hn hs ▸ mk_ne_zero2 _ _)
  rw [valuation_algebra_map_eq_mk2 v hr hn ht, valuation_algebra_map_eq_mk2 v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [mk_le_mk_iff5] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) hNormLt18
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem aeval_algebraMap_comm {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one' fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem valuation_aeval_monomial_lt_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) < 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [← Finset.mul_prod_erase _ _ hi]
  have h1 : ψ (f i ^ m i) < 1 := by
    rw [ψ.map_pow]
    exact pow_lt_one' (hf i) (Finsupp.mem_support_iff.mp hi)
  have h2 : ∏ j ∈ m.support.erase i, ψ (f j ^ m j) ≤ 1 := Finset.prod_le_one' fun j _ => by
    rw [ψ.map_pow]
    exact pow_le_one' (hf j).le _
  calc ψ (algebraMap _ R k) * (ψ (f i ^ m i) * ∏ j ∈ m.support.erase i, ψ (f j ^ m j))
      ≤ 1 * (ψ (f i ^ m i) * 1) := mul_le_mul' hk (mul_le_mul' le_rfl h2)
    _ < 1 := by rwa [one_mul, mul_one]

theorem valuation_aeval_le_one_of_coeff_norm_le_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => aeval_algebraMap_comm ψ f hf m _ (hc _ (hA m))

theorem aeval_derivative_eq {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (hc1 : ∀ k : PadicAlgCl p, ‖k‖ = 1 → ψ (algebraMap _ R k) = 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (h0 : ‖A.coeff 0‖ = 1) : ψ (MvPolynomial.aeval f A) = 1 := by
  classical
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ A.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    rw [h, norm_zero] at h0
    exact zero_ne_one h0
  have hProdLeOne4 : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      valuation_aeval_monomial_lt_one ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp [MvPolynomial.aeval_monomial]
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ hProdLeOne4), h1]

theorem extension_derivation_exists {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : ratFuncEvalHom hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap_eq, aeval_X]

theorem extension_derivation_shift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hRhoNeZero10 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := algebraMap_valuation_eq (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ hRhoNeZero10]
    ring
  have hg := H.ultrametric2 a ρ hA P
  rw [hx] at hg
  have haNormLt : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have hCoeffNormLe3 : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using haNormLt
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have hValZLeOne : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (hCoeffNormLe3 n)
  refine ⟨hValZLeOne, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (algebraMap_valuation_lt _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (algebraMap_valuation_lt _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem extension_derivation_log {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c)
    (hF : H.IsAdapted3 η) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (specializeReciprocalCoordinates c A).eval₂ (ratFuncEvalHom hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      boundedDerivProp ((H.v a ρ).comap (ratFuncEvalHom hE.free).toRingHom) 1 (specializeReciprocalCoordinates c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (ratFuncEvalHom hE.free).toRingHom with hj
  have hjX : j RatFunc.X = z := extension_derivation_exists hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (PadicRatFunc p) k) = algebraMap _ F k :=
    fun k => (ratFuncEvalHom hE.free).commutes k
  have hMapDivX : j (algebraMap _ (PadicRatFunc p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, hjX, hjc]
  have hcst := algebraMap_valuation_eq (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨hValZLeOne, hAuxRight⟩ := extension_derivation_shift H hA
  have hEtaValLt : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold specializeReciprocalCoordinates
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans hjX
      · exact (eval₂_C j η).trans hMapDivX
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show derivOperatorBound φ one_ne_zero (specializeReciprocalCoordinates c A) ≤ 1
    have hφ : ∀ e : PadicRatFunc p, derivOperatorBound φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (boundedDeriv_pow φ e).trans (Valuation.comap_apply _ _ _)
    refine valuation_aeval_le_one_of_coeff_norm_le_one _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [hjX]; exact hValZLeOne.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (PadicRatFunc p) c / RatFunc.X)).trans_le
          (by rw [hMapDivX]; exact hAuxRight.le)
      · show boundedDerivProp φ 1 X ≤ 1
        rw [boundedDerivProp, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine aeval_derivative_eq _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact hValZLeOne
    · exact hAuxRight
    · exact hEtaValLt

theorem extend_deriv_algebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : PadicRatFunc p →+* F) (η : F) (hη : w η ≤ 1) (E : (PadicRatFunc p)[X]) :
    w (E.eval₂ j η) ≤ boundedDerivProp (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ boundedDerivProp (w.comap j) 1 E := boundedDeriv_add _ _ _ n

theorem valuation_derivation_bound2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c)
    (hF : H.IsAdapted3 η) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (hP : HasCoprimeRationalUnitFactorization z c η) (g : F) :
    ∃ E E' : (PadicRatFunc p)[X], E'.eval₂ (ratFuncEvalHom hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (ratFuncEvalHom hE.free).toRingHom η / E'.eval₂ (ratFuncEvalHom hE.free).toRingHom η ∧
      boundedDerivProp ((H.v a ρ).comap (ratFuncEvalHom hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (ratFuncEvalHom hE.free).toRingHom η) ∧
      boundedDerivProp ((H.v a ρ).comap (ratFuncEvalHom hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (ratFuncEvalHom hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [boundedDeriv_sub]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, boundedDeriv_pow, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, denomPoly, -, hP0, hP1Spec, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, hAInt, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', hAPrime6, hBPrime4, hDenomNe23, hAB'⟩ := hu'
  have hIntegralBound : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (extension_derivation_log hE H hF hA A).1]
    exact (extend_deriv_algebraMap _ _ η hη _).trans ((extension_derivation_log hE H hF hA A).2.1 hA')
  have hValDenomOne := (extension_derivation_log hE H hF hA B).2.2 hBi hB0
  have hLogDerivB := (extension_derivation_log hE H hF hA B').2.2 hBPrime4 hDenomNe23
  have hEvalNeZero43 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hValDenomOne
    exact zero_ne_one hValDenomOne
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z denomPoly ≠ 0 := fun h => hP1Spec (transcendental_iff.mp hE.free denomPoly h)
  have hu0 : g * aeval z denomPoly / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z denomPoly / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, hValDenomOne, div_one]
    exact hIntegralBound A hAInt
  have h2 : H.v a ρ (g * aeval z denomPoly / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, hLogDerivB, div_one]
    exact hIntegralBound A' hAPrime6
  have hValRatioEq : H.v a ρ (g * aeval z denomPoly / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z denomPoly / aeval z P0) * (g * aeval z denomPoly / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z denomPoly / aeval z P0) * H.v a ρ (g * aeval z denomPoly / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z denomPoly / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z denomPoly / aeval z P0) := mul_one _
  have hRemainderEq : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z denomPoly / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ hEvalNeZero43]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [hRemainderEq, Valuation.map_mul, hValRatioEq, hValDenomOne, mul_one]
  set r : PadicRatFunc p := algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) P0 / algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) denomPoly
    with hr
  have hEmbedEq : (ratFuncEvalHom hE.free).toRingHom r = aeval z P0 / aeval z denomPoly := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (ratFuncLift_algebraMap_eq hE.free P0) (ratFuncLift_algebraMap_eq hE.free denomPoly)
  refine ⟨Polynomial.C r * specializeReciprocalCoordinates c A, specializeReciprocalCoordinates c B, ?_, ?_, ?_, ?_⟩
  · rw [(extension_derivation_log hE H hF hA B).1]
    exact hEvalNeZero43
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (extension_derivation_log hE H hF hA A).1,
      (extension_derivation_log hE H hF hA B).1, hEmbedEq, hRemainderEq]
    field_simp
  · rw [boundedDeriv_div _ one_ne_zero, boundedDeriv_pow, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (extension_derivation_log hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((extension_derivation_log hE H hF hA A).2.1 hAInt)
  · rw [(extension_derivation_log hE H hF hA B).1, hValDenomOne]
    exact (extension_derivation_log hE H hF hA B).2.1 hBi

theorem frame_eval_ne_zero {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ) (E E' H : S) (γ : Γ)
    (hDenomNe24 : ev E' ≠ 0) (hH : ev H ≠ 0) (hNormLeProd : N E ≤ γ * w (ev E'))
    (hNELower : N E' ≤ w (ev E')) (hNormLeH : N H ≤ w (ev H)) :
    w (quotientVariation ev Δ (E * H) (E' * H) - quotientVariation ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.val_le_norm E).trans hNormLeProd
  have hm1 := hQ.mul E H
  have hMTwoNeZero := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at hMTwoNeZero
  unfold quotientVariation
  rw [map_mul, map_mul, quotient_rule_identity _ _ _ _ _ _ _ _ hDenomNe24 hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := valuation_div_le_mul_of_div_eq w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero hDenomNe24 hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' hNormLeProd hNormLeH) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := valuation_div_le_mul_of_div_eq w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero hDenomNe24 (mul_ne_zero hDenomNe24 hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he hMTwoNeZero
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' hNELower hNormLeH) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem frame_deriv_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hDenomNe24 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (hNormLeProd : N E ≤ γ * w (ev E')) (hNELower : N E' ≤ w (ev E'))
    (hNormLeE : N G ≤ γ * w (ev G')) (hNormLeG : N G' ≤ w (ev G')) :
    w (quotientVariation ev Δ (E * G') (E' * G') - quotientVariation ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero hDenomNe24 hG'
  have key : quotientVariation ev Δ (E * G') (E' * G') - quotientVariation ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold quotientVariation
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have hEvalZero109 : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have hSumEq : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.div5, map_mul, ← mul_assoc]; exact mul_le_mul' hNormLeProd hNormLeG
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.div5, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' hNormLeE hNELower
    exact max_le ((hQ.sub4 _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [hSumEq]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T hEvalZero109).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := valuation_div_le_mul_of_div_eq w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem frame_ratio_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hDenomNe24 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (hNormLeProd : N E ≤ γ * w (ev E')) (hNELower : N E' ≤ w (ev E'))
    (hNormLeE : N G ≤ γ * w (ev G')) (hNormLeG : N G' ≤ w (ev G')) :
    w (quotientVariation ev Δ E E' - quotientVariation ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := frame_eval_ne_zero hQ E E' G' γ hDenomNe24 hG' hNormLeProd hNELower hNormLeG
  have h2 := frame_eval_ne_zero hQ G G' E' γ hG' hDenomNe24 hNormLeE hNormLeG hNELower
  have h3 := frame_deriv_bound hQ E E' G G' γ hDenomNe24 hG' heq hNormLeProd hNELower hNormLeE hNormLeG
  have e : quotientVariation ev Δ E E' - quotientVariation ev Δ G G' =
      (quotientVariation ev Δ (E * G') (E' * G') - quotientVariation ev Δ (G * E') (G' * E')) -
        (quotientVariation ev Δ (E * G') (E' * G') - quotientVariation ev Δ E E') +
        (quotientVariation ev Δ (G * E') (G' * E') - quotientVariation ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem valuation_div_le_of_le_mul {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem valuation_eq_mul_div {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem frame_quotient_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ) (E E' G G' : S)
    (hDenomNe24 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (hNormLeProd : N E ≤ w (ev E)) (hNELower : N E' ≤ w (ev E'))
    (hNormLeE : N G ≤ w (ev G)) (hNormLeG : N G' ≤ w (ev G')) :
    w (quotientVariation ev Δ (E * G' + G * E') (E' * G') - quotientVariation ev Δ E E' - quotientVariation ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [valuation_eq_mul_div w hDenomNe24]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [valuation_eq_mul_div w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have hNormMax2 : ev E' * ev G' ≠ 0 := mul_ne_zero hDenomNe24 hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' hNormLeProd hNormLeG
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' hNormLeE hNELower
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have hMainIdentity := derivative_identity_main (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) hDenomNe24 hG'
  simp only [quotientVariation, map_add, map_mul]
  rw [hMainIdentity]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine valuation_div_le_of_le_mul hNormMax2 ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.div5]; exact h1
    · rw [hQ.div5]; exact h2
  · refine valuation_div_le_of_le_mul hNormMax2 ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine valuation_div_le_of_le_mul hNormMax2 ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine valuation_div_le_of_le_mul (mul_ne_zero hNormMax2 hNormMax2) ?_
    have e : Δ (E' * G') - ev E' * Δ G' - Δ E' * ev G' =
        Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E' := by ring
    rw [map_mul, e]
    have hs : w (ev E * ev G' + ev G * ev E') ≤ M * (w (ev E') * w (ev G')) := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul]
        calc w (ev E) * w (ev G') ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
          _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
      · rw [map_mul]
        calc w (ev G) * w (ev E') ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
          _ = M * (w (ev E') * w (ev G')) := by ac_rfl
    have he : w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') ≤
        w (p : F) * (w (ev E') * w (ev G')) :=
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' hNELower hNormLeG) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem valuation_div_le_of_le_mul2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem quotientDeriv_cancel {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (hDenomNe24 : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    quotientVariation ev Δ (E * G) (E' * G') - ev E / ev E' * quotientVariation ev Δ G G' - ev G / ev G' * quotientVariation ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold quotientVariation
  rw [map_mul, map_mul]
  field_simp
  ring

theorem frame_quotient_deriv_le {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ) (E E' G G' : S)
    (hDenomNe24 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (hNormLeProd : N E ≤ w (ev E)) (hNELower : N E' ≤ w (ev E'))
    (hNormLeE : N G ≤ w (ev G)) (hNormLeG : N G' ≤ w (ev G')) :
    w (quotientVariation ev Δ (E * G) (E' * G') - ev E / ev E' * quotientVariation ev Δ G G' -
        ev G / ev G' * quotientVariation ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have hMainIdentity := quotientDeriv_cancel ev Δ E E' G G' hDenomNe24 hG'
  rw [hMainIdentity]
  have hNEEq : N E = w (ev E) := le_antisymm hNormLeProd (hQ.val_le_norm E)
  have hNEPrimeEq : N E' = w (ev E') := le_antisymm hNELower (hQ.val_le_norm E')
  have hNGEq : N G = w (ev G) := le_antisymm hNormLeE (hQ.val_le_norm G)
  have hNGPrimeEq : N G' = w (ev G') := le_antisymm hNormLeG (hQ.val_le_norm G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 hDenomNe24
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have hNormMax2 : ev E' * ev G' ≠ 0 := mul_ne_zero hDenomNe24 hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply valuation_div_le_of_le_mul2 w _ _ _ hNormMax2
    have h1 := hQ.mul E G
    rw [hNEEq, hNGEq] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Valuation.map_div, Valuation.map_div, Valuation.map_mul, div_eq_mul_inv,
      div_eq_mul_inv]
    have key : w (ev E) * (w (ev E'))⁻¹ * (w (ev G) * (w (ev G'))⁻¹) *
        (w (ev E') * w (ev G')) = w (ev E) * w (ev G) := by
      calc _ = w (ev E) * w (ev G) * (w (ev E') * (w (ev E'))⁻¹) *
            (w (ev G') * (w (ev G'))⁻¹) := by ac_rfl
        _ = w (ev E) * w (ev G) := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hd, mul_one, mul_one]
    rw [mul_assoc, key]
  · have h2 := hQ.mul E' G'
    rw [hNEPrimeEq, hNGPrimeEq, ← Valuation.map_mul] at h2
    have h3 := valuation_div_le_of_le_mul2 w _ _ _ hNormMax2 h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem frame_quotient_well_defined {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuedEvalFrame p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - quotientVariation ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' hDenomNe24 hg hN hN' using hrep
  have hEvMul : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (hDenomNe24 g)).mp (hg g)).symm
  have hValEvMul : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [hEvMul g, map_mul]
  refine ⟨fun g => quotientVariation ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hDenomNe24 g) (hDenomNe24 h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [hEvMul (g + h), hEvMul g, hEvMul h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [hValEvMul]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.div5, hQ.div5, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [hValEvMul, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [hValEvMul, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have hNormProdLe : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.div5, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := frame_ratio_bound hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (hDenomNe24 _) hB heq hN1 (hN' _) hN2 hNormProdLe
    have hH := frame_quotient_bound hQ (E g) (E' g) (E h) (E' h) (hDenomNe24 g) (hDenomNe24 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : quotientVariation ev Δ (E (g + h)) (E' (g + h)) - quotientVariation ev Δ (E g) (E' g) - quotientVariation ev Δ (E h) (E' h) =
        (quotientVariation ev Δ (E (g + h)) (E' (g + h)) - quotientVariation ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (quotientVariation ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - quotientVariation ev Δ (E g) (E' g)
          - quotientVariation ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hDenomNe24 g) (hDenomNe24 h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [hEvMul (g * h), hEvMul g, hEvMul h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [hValEvMul, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.div5, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [hValEvMul, hValEvMul, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have hNormProdLe : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.div5, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := frame_ratio_bound hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (hDenomNe24 _) hB heq hN1 (hN' _) hN2 hNormProdLe
    have hI := frame_quotient_deriv_le hQ (E g) (E' g) (E h) (E' h) (hDenomNe24 g) (hDenomNe24 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : quotientVariation ev Δ (E (g * h)) (E' (g * h)) - g * quotientVariation ev Δ (E h) (E' h)
        - h * quotientVariation ev Δ (E g) (E' g) =
        (quotientVariation ev Δ (E (g * h)) (E' (g * h)) - quotientVariation ev Δ (E g * E h) (E' g * E' h))
        + (quotientVariation ev Δ (E g * E h) (E' g * E' h) - g * quotientVariation ev Δ (E h) (E' h)
          - h * quotientVariation ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' hRatio hNEPrimeLower
    dsimp only
    generalize hgd : ev A / ev A' = g
    have hEvA : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [hEvA, hEvMul g]; ring
    have hNormLeProd : N A ≤ w g * w (ev A') := hRatio.trans (le_of_eq (by rw [hEvA, map_mul]))
    have hNormLeE : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (hValEvMul g))
    have key := frame_ratio_bound hQ A A' (E g) (E' g) (w g) hA' (hDenomNe24 g) heq hNormLeProd hNEPrimeLower hNormLeE (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem logTwist_add {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : logTwistPoly l a 0 = 0 := by
  simp [logTwistPoly, ex]

theorem logTwist_mul {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : logTwistPoly l a 1 = C (l 1) := by
  rw [← C_1, logTwistPoly_const, one_mul]

theorem logTwist_C {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    ratFuncVariation l a (algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) P) =
      algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) (logTwistPoly l a P - C (l 1) * P) := by
  unfold ratFuncVariation
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, logTwist_mul]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem logTwist_X {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : ratFuncVariation l a 0 = 0 := by
  have h := logTwist_C l a 0
  rw [map_zero, logTwist_add, mul_zero, sub_zero, map_zero] at h
  exact h

theorem logTwist_shift_eq {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    ratFuncVariation l a (algebraMap (PadicAlgCl p) (PadicRatFunc p) t) =
      algebraMap (PadicAlgCl p) (PadicRatFunc p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (PadicRatFunc p) x =
      algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (PadicRatFunc p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, logTwist_C, logTwistPoly_const, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem logTwist_one {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : ratFuncVariation l a 1 = 0 := by
  have h := logTwist_shift_eq l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem logTwist_pow {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    ratFuncVariation l a (RatFunc.X - algebraMap (PadicAlgCl p) (PadicRatFunc p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (PadicRatFunc p) a =
      algebraMap (PadicAlgCl p)[X] (PadicRatFunc p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : logTwistPoly l a (X - C a) = C (l 1) * (X - C a) := by
    unfold logTwistPoly
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, logTwist_C, hd, sub_self, map_zero]

theorem logTwist_derivation_eval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : isApproxLog p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, secondaryOrder (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, size2 (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    polynomialChainRuleValue (ratFuncEvalHom hz).toRingHom (ratFuncVariation l a) η s 1 = 0 ∧
    (∀ e, polynomialChainRuleValue (ratFuncEvalHom hz).toRingHom (ratFuncVariation l a) η s (Polynomial.C e) = ratFuncEvalHom hz (ratFuncVariation l a e)) ∧
    (∀ t, w (ratFuncEvalHom hz (ratFuncVariation l a (algebraMap (PadicAlgCl p) (PadicRatFunc p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    ratFuncEvalHom hz (ratFuncVariation l a (RatFunc.X - algebraMap (PadicAlgCl p) (PadicRatFunc p) a)) = 0 := by
  have hj0 : (ratFuncEvalHom hz).toRingHom (ratFuncVariation l a 0) = 0 := by rw [logTwist_X, map_zero]
  have hC : ∀ e, polynomialChainRuleValue (ratFuncEvalHom hz).toRingHom (ratFuncVariation l a) η s (Polynomial.C e) = ratFuncEvalHom hz (ratFuncVariation l a e) := by
    intro e
    unfold polynomialChainRuleValue
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul,
      add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (PadicRatFunc p)), logTwist_shift_eq, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [logTwist_shift_eq, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine valuation_le_prime_mul_of_norm_le w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [logTwist_pow, map_zero]

end centered_path_approximation_exists

theorem centered_path_approximation_exists : CenteredPathApproximationExistence := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : HasCoprimeRationalUnitFactorization z c η := centered_path_approximation_exists.basic_bound_of_frame p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : centered_path_approximation_exists.PadicRatFunc p →+* F, j = (centered_path_approximation_exists.ratFuncEvalHom hE.free).toRingHom := ⟨_, rfl⟩
  have hap : IsApproximateDerivation2 p ((H.v a ρ).comap j) (centered_path_approximation_exists.ratFuncVariation l a) := hj ▸ centered_path_approximation_exists.logDeriv_ratFunc_bound hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨hDegLe127, hdvd⟩ := centered_path_approximation_exists.generator_relation_nonzero hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (centered_path_approximation_exists.PadicRatFunc p)[X], m = X - centered_path_approximation_exists.specializeReciprocalCoordinates c Φ := ⟨_, rfl⟩
  rw [← hm] at hDegLe127 hdvd
  have hEvalEq85 : m.eval₂ j η = 0 := by
    have h1 := (centered_path_approximation_exists.extension_derivation_log hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have hNonzero : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd hNonzero
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (centered_path_approximation_exists.ratFuncVariation l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have hPencilZero : centered_path_approximation_exists.polynomialChainRuleValue j (centered_path_approximation_exists.ratFuncVariation l a) η s m = 0 := by
    rw [centered_path_approximation_exists.polynomialChainRuleValue, hs]
    field_simp
    ring
  obtain ⟨hPencilSpec, hsub, hAddBound7⟩ := centered_path_approximation_exists.extend_deriv_eq (H.v a ρ) j (centered_path_approximation_exists.ratFuncVariation l a) hap η s hη
  have hPartialXBound := centered_path_approximation_exists.partialX_valuation_bound (H.v a ρ) j (centered_path_approximation_exists.ratFuncVariation l a) hap η s hη
  have hQ : centered_path_approximation_exists.ValuedEvalFrame p (H.v a ρ) (Polynomial.eval₂RingHom j η) (centered_path_approximation_exists.boundedDerivProp ((H.v a ρ).comap j) 1)
      (centered_path_approximation_exists.polynomialChainRuleValue j (centered_path_approximation_exists.ratFuncVariation l a) η s) :=
    { val_le_norm := hPencilSpec
      map_zero13 := centered_path_approximation_exists.boundedDeriv_sub _ _
      sub4 := hsub
      N_add := centered_path_approximation_exists.boundedDeriv_one _ _
      div5 := centered_path_approximation_exists.boundedDeriv_div _ one_ne_zero
      add := hAddBound7
      mul := hPartialXBound
      ker := by
        intro E hEZero7
        obtain ⟨S, rfl⟩ := hdvd E hEZero7
        have h1 := hPartialXBound m S
        rw [hEvalEq85, hPencilZero, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [centered_path_approximation_exists.boundedDeriv_div _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (centered_path_approximation_exists.PadicRatFunc p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      centered_path_approximation_exists.boundedDerivProp ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      centered_path_approximation_exists.boundedDerivProp ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := centered_path_approximation_exists.valuation_derivation_bound2 hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', hDeltaAdd, hmul, hcomp⟩ := centered_path_approximation_exists.frame_quotient_well_defined hQ hrep
  obtain ⟨hK1, hK2, hK3, hK4_2⟩ := centered_path_approximation_exists.logTwist_derivation_eval l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have hEmbedEqJ : ∀ e, centered_path_approximation_exists.ratFuncEvalHom hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [hEmbedEqJ] at hK2 hK3 hK4_2
  have hUnitBall2 : centered_path_approximation_exists.boundedDerivProp ((H.v a ρ).comap j) 1 (1 : (centered_path_approximation_exists.PadicRatFunc p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, centered_path_approximation_exists.boundedDeriv_pow]
    simp
  have key : ∀ e : centered_path_approximation_exists.PadicRatFunc p, H.v a ρ (δ' (j e) - j (centered_path_approximation_exists.ratFuncVariation l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [centered_path_approximation_exists.boundedDeriv_pow]; simp) hUnitBall2
    simpa [centered_path_approximation_exists.quotientVariation, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : centered_path_approximation_exists.PadicRatFunc p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (centered_path_approximation_exists.ratFuncVariation l a p)) + (j (centered_path_approximation_exists.ratFuncVariation l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) t)
    have h2 := hK3 t
    have ht : j (algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) t) = algebraMap _ F t := by
      rw [hj]; exact (centered_path_approximation_exists.ratFuncEvalHom hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (centered_path_approximation_exists.ratFuncVariation l a (algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) t))) +
          (j (centered_path_approximation_exists.ratFuncVariation l a (algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hZNe6 : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) a)
    have hjSub : j (RatFunc.X - algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) a) = z - algebraMap _ F a := by
      have hX : centered_path_approximation_exists.ratFuncEvalHom hE.free RatFunc.X = z := by
        have := centered_path_approximation_exists.ratFuncLift_algebraMap_eq hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show centered_path_approximation_exists.ratFuncEvalHom hE.free (RatFunc.X - algebraMap _ (centered_path_approximation_exists.PadicRatFunc p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [hjSub, hK4_2, sub_zero] at h1
    exact h1
  exact centered_path_approximation_exists.exists_path_approximation_vanishing_on_shift l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨hDeltaAdd, hmul, hprime⟩
    hc hZNe6

end ArithmeticCore.PadicCubicGrowth
