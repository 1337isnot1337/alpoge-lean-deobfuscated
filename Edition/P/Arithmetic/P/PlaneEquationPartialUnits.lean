/- Reading edition
Shows the plane equation’s Y-derivative is nonzero for transcendental f, and derives unit
valuations of partial derivatives from local factorizations of f − a and z − c in the
generated ring.
-/

import P.Arithmetic.L.LocalPlaneChartModelConstruction

noncomputable section
namespace ArithmeticCore.Pipeline.LocalChartSelection
open coordinateData.V IsLocalRing Polynomial IntermediateField Module PlaneChartConstruction
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : hasMonicRelation f z R G)
include E

theorem aeval_aeval_relation_eq_zero : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem exists_integral_quotient_of_eval_eq_zero {p : K[X][Y]} (hp : p ∈ bivariatePolynomialSubring R) (h : aevalAeval f z p = 0) : ∃ q ∈ bivariatePolynomialSubring R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, mem_of_monic_mul_mem E.mem E.monic hp, rfl⟩

theorem derivative_eval_ne_zero (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := finite_dimensional_over_parameter hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem integralPlaneEquation_top : hasMonicRelation f z ⊤ G := ⟨mem_coeffRing_iff.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ bivariatePolynomialSubring R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (aeval_aeval_mem_gen hp))

theorem partialX_val_one_of_factor (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (coeffDerivative5 G)) = 1 := by
  replace hs := exists_aeval_aeval_eq_of_mem_gen hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_aeval_aeval_eq_of_mem_gen hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := exists_integral_quotient_of_eval_eq_zero E (sub_mem (mul_mem hs (sub_mem c_x_mem (C_C_mem_coeffRing ha)))
    (mul_mem (sub_mem Y_mem_coeffRing (C_C_mem_coeffRing hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (coeffDerivative5 p)) k
  simp only [partial_x_sub, partial_x_mul, partial_x_c, partialX_Y2, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, aeval_aeval_relation_eq_zero E] at k
  refine (hA _ (aeval_aeval_mem_gen (partial_x_mem E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (partial_x_mem hs))) (small v hA h2 (partial_x_mem hw)) using 2
  linear_combination k

theorem derivative_val_one_of_factor (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := exists_aeval_aeval_eq_of_mem_gen hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_aeval_aeval_eq_of_mem_gen hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := exists_integral_quotient_of_eval_eq_zero E (sub_mem (mul_mem hs (sub_mem Y_mem_coeffRing (C_C_mem_coeffRing hc)))
    (mul_mem (sub_mem c_x_mem (C_C_mem_coeffRing ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, aeval_aeval_relation_eq_zero E] at k
  refine (hA _ (aeval_aeval_mem_gen (derivative_mem E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (derivative_mem hs))) (small v hA h1 (derivative_mem hw)) using 2
  linear_combination k

theorem second_derivative_val_one_of_node (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := exists_aeval_aeval_eq_of_mem_gen hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_aeval_aeval_eq_of_mem_gen hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := exists_aeval_aeval_eq_of_mem_gen hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := exists_integral_quotient_of_eval_eq_zero E (sub_mem (mul_mem (mul_mem hs Y_mem_coeffRing) Y_mem_coeffRing)
    (add_mem (mul_mem (sub_mem c_x_mem (C_C_mem_coeffRing ha)) hw) (mul_mem (C_C_mem_coeffRing hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, aeval_aeval_relation_eq_zero E] at k
  refine (hA _ (aeval_aeval_mem_gen (derivative_mem (derivative_mem E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (derivative_mem hq) (derivative_mem hq))))
    (v.map_add_lt (small v hA h1 (derivative_mem (derivative_mem hw))) (small v hA h3 (derivative_mem (derivative_mem hr)))))
    (small v hA h2 (add_mem (mul_mem (derivative_mem (derivative_mem hs)) Y_mem_coeffRing) (nsmul_mem (derivative_mem hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem generic2 (hf : Transcendental K f) (d : Derivation K L L) (P : Place2 K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := integralPlaneEquation_top E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (gen_le_iff (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => valuation_constant_le_one P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := derivative_eval_ne_zero E hf
  have k := derivation_aeval_aeval2 (f := f) (z := z) d G
  rw [aeval_aeval_relation_eq_zero E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (coeffDerivative5 G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := exists_aeval_aeval_eq_of_mem_gen hy
    have : d (aevalAeval f z p) = aevalAeval f z (coeffDerivative5 p * derivative G - derivative p * coeffDerivative5 G) * θ := by
      rw [derivation_aeval_aeval2, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (aeval_aeval_mem_gen (mem_coeffRing_iff.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.valuation_sub_ev_lt_one h1
    have t2 := P.valuation_sub_ev_lt_one h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => transcendental_iff_not_constant.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, hClearSpec⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := valuation_derivation_le_uniformizer d P h1
      rwa [e1, map_mul, derivative_val_one_of_factor E P.1 hA s1 hClearSpec trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, hClearSpec⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := valuation_derivation_le_uniformizer d P h2
      rwa [e2, Valuation.map_neg, map_mul, partialX_val_one_of_factor E P.1 hA s1 hClearSpec trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, hClearSpec⟩ := h P.u (valuation_uniformizer_lt_one P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ hClearSpec) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_uniformizer_lt_one P).le).trans (le _ s1)

omit E in
theorem order_one_iff_derivation_valuation_eq {d : Derivation K L L} (hd : d ≠ 0) (P : Place2 K L) {y : L} (h : P.1 y < 1) :
    P.ord2 y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (deriv_uniformizer_ne_zero_and_val_eq hd P e).2, fun e => ?_⟩
  have l := val_div_uniformizer_le_one P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (deriv_uniformizer_ne_zero_and_val_eq hd P P.uniformizer_spec.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (uniformizer_ne_zero P)).symm⟩
  rw [mul_div_cancel_left₀ _ (uniformizer_ne_zero P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [Place2.ord2, map_mul, l', mul_one]; exact P.uniformizer_spec.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (valuation_derivation_le_uniformizer d P l) _).trans_lt (mul_lt_of_lt_one_left n (valuation_uniformizer_lt_one P))
    · exact mul_lt_of_lt_one_left n l'

end ArithmeticCore.Pipeline.LocalChartSelection
