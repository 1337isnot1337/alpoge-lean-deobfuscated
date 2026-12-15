/- Reading edition
For the curve y² = x⁸ − c x⁶ − x² + c, derives a derivative identity and integrality over
valuation rings, then shows the good split property fails at a place above 5 when 5
divides c.
-/

import P.SurfaceInequalities.O.OcticCurveNotGoodSplit
import P.SurfaceInequalities.O.OcticBezoutSeparability

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.OcticCurve

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 Val CyclicGraphData
open errorSubspace (split components2)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem curve_coordinates_integral_over_x (V : ValuationSubring K) {c s x a : K} (hc : c ∈ V) (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - c * x ^ 6 - x ^ 2 + c) (h0 : V.valuation (6 * (1 - c ^ 3) ^ 2) = 1)
    (h1 : (1 / x) ^ 2 * (s * a) ∈ V) (h2 : (x * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) / a) ^ 2 * (s * a) ∈ V) : s ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * s ∈ V) : s ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : s * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    refine aux h0 ?_
    convert add_mem (mul_mem (mul_mem (mem_of_inputs hc h).1 (pow_mem h 2)) h1) (mul_mem (mem_of_inputs hc h).2 h3) using 1
    rw [← polynomial_derivative_bezout_identity c x, ← e]
    field_simp
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem derivative_octic (X : Frame k K) (c : ℕ) :
    X.D (X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) = X.x * (8 * X.x ^ 6 - 6 * c * X.x ^ 4 - 2) := by
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, X.D.map_natCast, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem algebraMap_disc_const (c : ℕ) : algebraMap k K (6 * (1 - c ^ 3) ^ 2) = 6 * (1 - c ^ 3) ^ 2 := by
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_natCast]

theorem inv_sq_mem_weight_two [IsCurveFunctionField k K] (cl : FunctionFieldInputs) (nodalReduction : GluingAndGenusBound.FrameDifferentOrder) (X : Frame k K) {y : K} (hy : y ≠ 0) {c : ℕ}
    (c1 : (6 * (1 - c ^ 3) ^ 2 * c : k) ≠ 0) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) :
    (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  refine (mem_section_space_iff_forall_places cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := nodalReduction k K X Q
  have hD := derivative_octic X c
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.OrderAtLeast3 0 x
  · have hx := (cl.hMemIff k K Q x).mpr h
    have hc := natCast_mem Q.R c
    have h1 : Q.OrderAtLeast3 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem]
      rw [cl.hMemIff, Q.upperTail_iff_of_ne_zero (pow_ne_zero 2 hy), Q.order_pow18 cl.existence3 hy] at this
      exact .inr (by omega)
    obtain ⟨hp, hq⟩ := mem_of_inputs hc hx
    have h2 : 6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x ∈ Q.R ∧
        (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]
    rw [cl.hMemIff, cl.hMemIff] at h2
    have h3 := Q.bounded_mul67 cl.existence3 (Q.ordGe_zero_algebraMap cl.valZero (6 * (1 - c ^ 3) ^ 2 * c)⁻¹) (Q.bounded_sub8 cl.existence3 cl.dualSpan
      (Q.bounded_mul67 cl.existence3 h2.1 (Q.bounded_mono232 (neg_nonpos.mpr (d1 h)) h1)) (Q.bounded_mul67 cl.existence3 h2.2 (derivation_order_bound cl X h1)))
    convert order_pow20 cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    rw [eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr c1), mul_inv_eq_iff_eq_mul₀ hy, map_mul, algebraMap_disc_const, map_natCast]
    linear_combination -(6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x) * e +
      (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * hD + (x ^ 7 - c * x ^ 5 - x) * x * polynomial_derivative_bezout_identity (c : K) x
  · have t := HasWitness.exists_prime_valuation_of_not_integral cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.upperTail_iff_of_ne_zero x0] at h
    have hDvd43 := HasWitness.const cl (y := Q) c
    have h1 := (((((hDvd43.mul cl (t.pow cl 8)).sub2 cl (t.pow cl 6)).sub2 cl (hDvd43.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).inv2 cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.bounded_mul67 cl.existence3 (order_pow20 cl (.inr (Q.valuation_order_inv cl.existence3 x0).ge : Q.OrderAtLeast3 (-Q.order3 x) x⁻¹) 8) h1
    refine Q.bounded_mono232 (m := (8 : ℕ) * -Q.order3 x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_natCast, map_one]
    congr 1
    field_simp
    ring

theorem not_good_split_of_octic_curve (cl : FunctionFieldInputs) (nodalReduction : GluingAndGenusBound.FrameDifferentOrder) (va : Val.BoxEstimates) (pl : TangentFrame.PlaceProperties) {F K : Type} [Field F]
    [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] {n g : ℕ} (P : GaloisEquivariantPlaneModel F K n)
    (X : Frame Qbar K) {y : K} (l : FinitePlace F) (top : adjoin Qbar {X.x, y} = ⊤) (hy : y ≠ 0) {c : ℕ} (c0 : c ≠ 0)
    (hDvd43 : 5 ∣ c) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) (rat : P.IsDefinedOver F X.x) (hl : l 5 < 1) :
    ¬ExistsAdaptedRationalGenerators P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.finPow]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.finPow, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.init3 Qbar _ nat
  generalize E.fin l = v at *
  have hvEq (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast hvEq n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast hvEq 5 ▸ hl
  replace hDvd43 : β c < 1 := by
    obtain ⟨d, rfl⟩ := hDvd43
    rw [Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (nat d)).trans_lt hl
  have hBeta6 : β 6 = 1 := by
    rw [show (6 : Qbar) = 1 + 5 by norm_num]
    exact β.map_one_add_of_lt hl
  have unit : β (6 * (1 - c ^ 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, hBeta6, β.map_one_sub_of_lt (by rw [map_pow]; exact pow_lt_one' hDvd43 three_ne_zero), one_pow, one_mul]
  have c1 : (6 * (1 - c ^ 3) ^ 2 * c : Qbar) ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, map_zero] at unit; exact zero_ne_one unit) (Nat.cast_ne_zero.mpr c0)
  have hBeta2 : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← hBeta6, show (6 : Qbar) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 3))
  have x0 : X.x ≠ 0 := by simpa using frame_coordinate_ne_algebraMap X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp ((h1 2 le_rfl).1.ge (inv_sq_mem_weight_two cl nodalReduction X hy c1 e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, hvEq] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, hVMem, hVAux⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at hVAux
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at hVAux
    have h4 : V.valuation (algebraMap Qbar K (6 * (1 - c ^ 3) ^ 2)) = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((hVMem (6 * (1 - c ^ 3) ^ 2)⁻¹).mpr (by rw [hvEq, map_inv₀, unit]; simp))
      rw [map_inv₀, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hVMem _).mpr (by rw [hvEq, unit]; simp))) (h5.resolve_left ?_)
      rw [le_zero_iff, map_eq_zero, map_eq_zero]
      exact left_ne_zero_of_mul c1
    rw [algebraMap_disc_const] at h4
    have := (hi j).trans ((hVMem _).mp (curve_coordinates_integral_over_x V (natCast_mem V c) x0 y2 e h4 (X.hD ▸ hVAux X.x (by simp))
      (by rw [← derivative_octic X c, ← e]; exact hVAux _ (by simp))))
    exact_mod_cast hvEq _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (c : Qbar) (n := m + 2) m.succ.succ_pos
  have hBetaCPos : 0 < β c := (Valuation.pos_iff β).mpr (right_ne_zero_of_mul c1)
  have hRootPow (m) : β (r m) ^ (m + 2) = β c := by rw [← map_pow, hr]
  have hRPos (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, hBetaCPos.ne] using hRootPow m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (hRootPow m ▸ hDvd43)
  have := (cl.poleDegree Qbar K X.x (frame_coordinate_ne_algebraMap X)).1
  choose μ hμ using fun m => (va.normalizedCoordinate2 Qbar K β X.x 0).1 (β (r m)) (hRPos m)
    (fun h => (minpoly.mem_range_of_degree_eq_one Qbar _ (IsAlgClosed.degree_eq_one_of_irreducible Qbar
      (minpoly.irreducible h.isIntegral))).elim fun a ha => frame_coordinate_ne_algebraMap X a ha.symm) inferInstance
  have hMuAlg (m a) : μ m (algebraMap Qbar K a) = β a := by
    have := hμ m (.C a)
    rw [Polynomial.aeval_C, (va.poly Qbar β 0 (β (r m)) (hRPos m)).const] at this
    exact_mod_cast this
  have hMuC (m) : μ m c = β (r m) ^ (m + 2) := by rw [hRootPow, ← hMuAlg m, map_natCast (algebraMap Qbar K)]
  have hMuX (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly Qbar β 0 (β (r m)) (hRPos m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / c ∈ {φ ∈ (μ m').valuationSubring | P.IsDefinedOver F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq,
      and_iff_left (show P.IsDefinedOver F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_natCast]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, hMuX, hMuC, div_le_one₀ (pow_pos (hRPos _) _),
      pow_le_pow_iff_right_of_lt_one₀ (hRPos _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.IsDefinedOver F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, hMuAlg, hvEq]
    exact NNReal.coe_le_coe.symm
  have hySqMem : y ^ 2 ∈ Qbar⟮X.x⟯ := by
    have := mem_adjoin_simple_self Qbar X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, _root_.natCast_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top hySqMem u
    refine components2 (X.x • X.D) (μ m) _ (by rw [← hBeta2, ← hMuAlg m, map_ofNat (algebraMap Qbar K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) hySqMem)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hMuX]
    exact_mod_cast DerivativeValuationBound.radius_mul_valuation_deriv_le_of_mem_adjoin va.poly X β 0 (ρ := β (r m)) (hRPos m) _ (hμ m) a ha
  have hzEq : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, hMuAlg, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, hMuX, e] at hzEq
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine hzEq.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, hMuX, hMuC, ← pow_add] <;> exact h7 _ (by omega)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.OcticCurve
