/- Reading edition
Develops a localized subring at a place and shows, using partial derivatives of a defining
polynomial in two variables, that both partials cannot vanish at a smooth regular point.
-/

import P.Arithmetic.B.BivariateEvaluationAndDifferentiation

noncomputable section
namespace ArithmeticCore.Pipeline.Local4
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem valuation_mul_lt_one8 (P : Place2 K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem partial_derivs_eval_close (P : Place2 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (coeffDerivative5 (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := val_le_one_of_sub_constant_lt_one P ha
  have hz := val_le_one_of_sub_constant_lt_one P hb
  constructor
  · convert P.1.map_add_lt (valuation_mul_lt_one8 P ha (valuation_aeval_aeval_le_one P hx hz (hDivides H))) (valuation_mul_lt_one8 P hb (valuation_aeval_aeval_le_one P hx hz (hDivides H'))) using 2
    simp only [partial_x_eq_derivative_x, derivative_x_add, derivative_x_mul, derivative_x_sub, derivative_x_C, derivative_x_Y]
    simp
    ring
  · convert P.1.map_add_lt (valuation_mul_lt_one8 P ha (valuation_aeval_aeval_le_one P hx hz (derivative H)))
      (valuation_mul_lt_one8 P hb (valuation_aeval_aeval_le_one P hx hz (derivative H'))) using 2
    simp
    ring

theorem aeval_aeval_linear_combination (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem exists_ideal_decomp_of_val_lt_one (P : Place2 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := exists_bivariate_linear_decomposition a b p
  have hx := val_le_one_of_sub_constant_lt_one P ha
  have hz := val_le_one_of_sub_constant_lt_one P hb
  have : c = 0 := by
    refine residue_representative_unique P ?_ (by simpa using hp)
    convert P.1.map_add_lt (valuation_mul_lt_one8 P ha (valuation_aeval_aeval_le_one P hx hz H)) (valuation_mul_lt_one8 P hb (valuation_aeval_aeval_le_one P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem val_eq_one_iff_of_sub_lt_one (P : Place2 K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def localizationAtPlace (A : Subring L) (P : Place2 K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem mem_regular_of_mem {A : Subring L} {P : Place2 K L} {y : L} (h : y ∈ A) : y ∈ localizationAtPlace A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem inv_mem_regular_of_val_eq_one {A : Subring L} {P : Place2 K L} {y : L} (h : y ∈ localizationAtPlace A P) (e : P.1 y = 1) : y⁻¹ ∈ localizationAtPlace A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem div_mem_of_order_le_of_valuation_le_one (P : Place2 K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.ord2 q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.order_pos_iff_valuation_lt_one q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := valuation_mul_lt_one8 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.order_mul3 (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.order_pos_iff_valuation_lt_one s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem div_mem_localization_of_smooth_relation (P : Place2 K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (hUnitEval4 : P.1 (aevalAeval x z (coeffDerivative5 G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ localizationAtPlace A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.valuation_sub_ev_lt_one (le x hx)
  have hb := P.valuation_sub_ev_lt_one (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ localizationAtPlace A P := fun H =>
    mem_regular_of_mem (aeval_aeval_mem_of_coeff_mem2 (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have hxSubNe2 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_constant.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ localizationAtPlace A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ localizationAtPlace A P := by
    obtain ⟨H, H', rfl⟩ := exists_ideal_decomp_of_val_lt_one P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := partial_derivs_eval_close P ha hb H H'
    rw [val_eq_one_iff_of_sub_lt_one P d, val_eq_one_iff_of_sub_lt_one P d'] at hUnitEval4
    rw [aeval_aeval_linear_combination] at hG
    rcases hUnitEval4 with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have hzSubNe : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero hxSubNe2 n hG
      refine ⟨_, hzSubNe, hb, ?_, by rw [div_self hzSubNe]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (inv_mem_regular_of_val_eq_one (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, hxSubNe2, ha, by rw [div_self hxSubNe2]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (inv_mem_regular_of_val_eq_one (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine div_mem_of_order_le_of_valuation_le_one P _ ?_ (fun a => inv_mem_regular_of_val_eq_one) s0 hs ?_ (P.ord2 q).toNat _ (mem_regular_of_mem hp) _ (mem_regular_of_mem hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, hPoly⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ hPoly
    obtain ⟨H, H', rfl⟩ := exists_ideal_decomp_of_val_lt_one P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [aeval_aeval_linear_combination] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have hWNe : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (inv_mem_regular_of_val_eq_one (mem_regular_of_mem hw) e'))
      (inv_mem_regular_of_val_eq_one (mem_regular_of_mem ht) e) using 1
    field_simp
    linear_combination hr

theorem not_both_partials_small (P : Place2 K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (coeffDerivative5 G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.valuation_sub_ev_lt_one hx
  have hb := P.valuation_sub_ev_lt_one hz
  have hxSubNe2 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_constant.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have hGDvd := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← aeval_aeval_linear_combination, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := partial_derivs_eval_close P ha hb H H'
    rw [Ne, Ne, ← val_eq_one_iff_of_sub_lt_one P d, ← val_eq_one_iff_of_sub_lt_one P d', e, partial_x_eq_derivative_x, derivative_x_mul, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), hGDvd, zero_mul, add_zero]
    exact ⟨(valuation_mul_lt_one8 P h (valuation_aeval_aeval_le_one P hx hz T)).ne, (valuation_mul_lt_one8 P h' (valuation_aeval_aeval_le_one P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have hzSubNe : z - algebraMap K L (P.ev z) ≠ 0 := fun c => hxSubNe2 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end ArithmeticCore.Pipeline.Local4
