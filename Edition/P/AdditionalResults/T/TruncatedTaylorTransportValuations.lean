/- Reading edition
Bounds valuation errors in truncated Taylor evaluation and covariant transport, then uses
the quadratic leading term of the upper right entry to rule out excessive approximation.
-/

import Mathlib
import P.AdditionalResults.D.DerivationAndTransportStatements
import P.AdditionalResults.P.PolynomialDerivationsAndFormalTransport
import P.AdditionalResults.C.ConnectionMatrixTransportIdentities
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.TaylorTransportBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M CyclicIsogenyBounds.M.FormalTransport

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def DominatesIterates (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem bounded_zero8 (k : ℤ) : DominatesIterates nu k 0 := by simp [DominatesIterates]

theorem bounded_add8 {k : ℤ} {x y : K} (hx : DominatesIterates nu k x) (hy : DominatesIterates nu k y) : DominatesIterates nu k (x + y) :=
  nu.map_le_add hx hy

theorem bounded_neg7 {k : ℤ} {x : K} (hx : DominatesIterates nu k x) : DominatesIterates nu k (-x) := by
  unfold DominatesIterates; rwa [nu.map_neg]

theorem bounded_sub8 {k : ℤ} {x y : K} (hx : DominatesIterates nu k x) (hy : DominatesIterates nu k y) : DominatesIterates nu k (x - y) := by
  rw [sub_eq_add_neg]; exact bounded_add8 nu hx (bounded_neg7 nu hy)

theorem bounded_mul67 {a b : ℤ} {x y : K} (hx : DominatesIterates nu a x) (hy : DominatesIterates nu b y) : DominatesIterates nu (a + b) (x * y) := by
  unfold DominatesIterates at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem bounded_mono232 {a b : ℤ} {x : K} (hab : a ≤ b) (hx : DominatesIterates nu b x) : DominatesIterates nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem bounded_sum27 {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, DominatesIterates nu k (f i)) :
    DominatesIterates nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem upper_tail_pow {a : ℤ} {x : K} (hx : DominatesIterates nu a x) (n : ℕ) : DominatesIterates nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [DominatesIterates]
  | succ n ih =>
    rw [pow_succ]
    have := bounded_mul67 nu ih hx
    convert this using 2; push_cast; ring

theorem ordGe_zero_one : DominatesIterates nu 0 (1 : K) := by simp [DominatesIterates]

theorem valuation_bound_of_eq {k : ℤ} {x y : K} (h : x = y) (hy : DominatesIterates nu k y) : DominatesIterates nu k x := h ▸ hy

end Val

section consistentBlockSum
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem valuation_rat_nonneg (c : ℚ) : DominatesIterates nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, DominatesIterates]
  · unfold DominatesIterates; rw [hQ c hc]; simp

theorem bounded_aeval4 {y : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (p : FiveVarPoly ℚ) : DominatesIterates nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact valuation_rat_nonneg nu hQ a
  | add p q hp hq => rw [map_add]; exact bounded_add8 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using bounded_mul67 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVarPoly ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem valuation_ev_nonneg {y : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) {t : K} (ht : DominatesIterates nu 0 t) (μ : ℕ)
    (u : PowerSeries (FiveVarPoly ℚ)) : DominatesIterates nu 0 (ev y t μ u) := by
  refine bounded_sum27 nu _ _ 0 fun j _ => ?_
  simpa using bounded_mul67 nu (bounded_aeval4 nu hQ hy _) (by simpa using upper_tail_pow nu ht j)

omit hQ in
theorem ev_add (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (FiveVarPoly ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem ev_substitution (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (FiveVarPoly ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem ev_algebraMap (y : Fin 5 → K) (t : K) (μ : ℕ) (b : FiveVarPoly ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem ev_mul_C (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVarPoly ℚ)) (b : FiveVarPoly ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem ev_eq_eval_trunc (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVarPoly ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem valuation_eval_poly_nonneg {y : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) {t : K} (ht : DominatesIterates nu 0 t)
    (r : Polynomial (FiveVarPoly ℚ)) : DominatesIterates nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine bounded_sum27 nu _ _ 0 fun j _ => ?_
  simpa using bounded_mul67 nu (bounded_aeval4 nu hQ hy (r.coeff j)) (by simpa using upper_tail_pow nu ht j)

theorem ev_mul {y : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) {t : K} (ht : DominatesIterates nu 1 t) (μ : ℕ)
    (u v : PowerSeries (FiveVarPoly ℚ)) :
    DominatesIterates nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (FiveVarPoly ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [ev_eq_eval_trunc, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [ev_eq_eval_trunc, ev_eq_eval_trunc, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (FiveVarPoly ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (FiveVarPoly ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := bounded_mul67 nu (upper_tail_pow nu ht (μ + 1)) (valuation_eval_poly_nonneg nu hQ hy hPos12 r)
  refine bounded_mono232 nu (le_of_eq ?_) this
  push_cast; ring

end consistentBlockSum

section HasGradedExpansion

theorem exists_taylor_ring_hom : ∃ Φ : FiveVarPoly ℚ →+* PowerSeries (FiveVarPoly ℚ), ∀ b, Φ b = formalTaylorSeries b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := CyclicIsogenyBounds.G.taylor_hom_and_derivative (FiveVarPoly ℚ) (FiveVarPoly ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem formal_taylor_add (b c : FiveVarPoly ℚ) : formalTaylorSeries (b + c) = formalTaylorSeries b + formalTaylorSeries c := by
  obtain ⟨Φ, hΦ⟩ := exists_taylor_ring_hom; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem formal_taylor_mul (b c : FiveVarPoly ℚ) : formalTaylorSeries (b * c) = formalTaylorSeries b * formalTaylorSeries c := by
  obtain ⟨Φ, hΦ⟩ := exists_taylor_ring_hom; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem formal_taylor_C (a : ℚ) : formalTaylorSeries (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [formalTaylorSeries]
  | succ j =>
    have h0 : D ℚ (C a : FiveVarPoly ℚ) = 0 := by
      rw [show (C a : FiveVarPoly ℚ) = algebraMap ℚ (FiveVarPoly ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [formalTaylorSeries, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem iterate_D_relation_eq_mul (j : ℕ) : ∃ c : FiveVarPoly ℚ, (D ℚ)^[j] (hrZeroCond ℚ) = c * hrZeroCond ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * aVar ℚ * (2 * lambdaVar ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, D_parameter_relation ℚ, smul_eq_mul, smul_eq_mul]
    ring

end HasGradedExpansion

section IsNearInteger
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem taylor_congr_of_coord_congr {y q : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (hq : ∀ i, DominatesIterates nu 0 (q i)) {t : K}
    (ht : DominatesIterates nu 1 t) (μ : ℕ) (hg : ∀ i, DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries (X i)) - q i)) (b : FiveVarPoly ℚ) :
    DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries b) - aeval q b) := by
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [formal_taylor_C, ev_algebraMap, aeval_C, aeval_C, sub_self]; exact bounded_zero8 nu _
  | add p r hp hr =>
    rw [formal_taylor_add, ev_add, map_add, add_sub_add_comm]; exact bounded_add8 nu hp hr
  | mul_X p n hp =>
    rw [formal_taylor_mul, map_mul, aeval_X]
    have e : ev y t μ (formalTaylorSeries p * formalTaylorSeries (X n)) - aeval q p * q n =
        (ev y t μ (formalTaylorSeries p * formalTaylorSeries (X n)) - ev y t μ (formalTaylorSeries p) * ev y t μ (formalTaylorSeries (X n))) +
        ev y t μ (formalTaylorSeries p) * (ev y t μ (formalTaylorSeries (X n)) - q n) + q n * (ev y t μ (formalTaylorSeries p) - aeval q p) := by
      ring
    rw [e]
    refine bounded_add8 nu (bounded_add8 nu (ev_mul nu hQ hy ht μ _ _) ?_) ?_
    · simpa using bounded_mul67 nu (valuation_ev_nonneg nu hQ hy hPos12 μ (formalTaylorSeries p)) (hg n)
    · simpa using bounded_mul67 nu (hq n) hp

omit hQ in
theorem ev_taylor_lambda (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (formalTaylorSeries (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : FiveVarPoly ℚ) = 1 := D_lambdaVar ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : FiveVarPoly ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [formalTaylorSeries, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem taylor_congr_of_parameter_congr {y q : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (hq : ∀ i, DominatesIterates nu 0 (q i)) {t : K}
    (ht : DominatesIterates nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (hqPos2 : q 0 = y 0 + t)
    (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries (X i)) - q i))
    (b : FiveVarPoly ℚ) : DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries b) - aeval q b) := by
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  set e1 := ev y t μ (formalTaylorSeries (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (hrZeroCond ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [hrZeroCond, lambdaVar, aVar]
  have hEvalZero3 : ev y t μ (formalTaylorSeries (hrZeroCond ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := iterate_D_relation_eq_mul j
    simp [formalTaylorSeries, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, hDistLe]
  have step : ∀ q' : Fin 5 → K, (∀ i, DominatesIterates nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      DominatesIterates nu (μ + 1) (e1 - q' 1) → ∀ b : FiveVarPoly ℚ, DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries b) - aeval q' b) := by
    intro q' hq' h0 hUpdateEq h1
    refine taylor_congr_of_coord_congr nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev_taylor_lambda y t μ hμ, h0, hqPos2, sub_self]; exact bounded_zero8 nu _
    · exact h1
    · show DominatesIterates nu _ (ev y t μ (formalTaylorSeries (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [hUpdateEq 2 (by simp)]
    · show DominatesIterates nu _ (ev y t μ (formalTaylorSeries (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [hUpdateEq 3 (by simp)]
    · show DominatesIterates nu _ (ev y t μ (formalTaylorSeries (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [hUpdateEq 4 (by simp)]
  have hUpdatedStep := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using valuation_ev_nonneg nu hQ hy hPos12 μ (formalTaylorSeries (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact bounded_zero8 nu _) (hrZeroCond ℚ)
  rw [hEvalZero3, zero_sub, hr0] at hUpdatedStep
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at hUpdatedStep
  have h1 : DominatesIterates nu (μ + 1) (e1 - q 1) := by
    have := bounded_neg7 nu (bounded_mul67 nu (hq 1) hUpdatedStep)
    rw [zero_add] at this
    refine valuation_bound_of_eq nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end IsNearInteger

section IsDerivation
variable {K : Type} [Field K] [CharZero K]

theorem aeval_D_X_int_eq_rat (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [D_X]

theorem aeval_V_X_int_eq_rat (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, e_X, h_X, partial_p_X]

theorem deriv_coord_decomposition (d : Derivation ℚ K K) (y : Fin 5 → K) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricNorm d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [D_X, V, e_X, h_X, partial_p_X, Fin.sum_univ_three]
  · have h := congrArg d hDistLe
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [D_X, V, e_X, h_X, partial_p_X, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * hDistLe
  · have := hn 0
    simp only [parameterIndex3, aeval_D_X_int_eq_rat, aeval_V_X_int_eq_rat] at this
    simpa using this
  · have := hn 1
    simp only [parameterIndex3, aeval_D_X_int_eq_rat, aeval_V_X_int_eq_rat] at this
    simpa using this
  · have := hn 2
    simp only [parameterIndex3, aeval_D_X_int_eq_rat, aeval_V_X_int_eq_rat] at this
    simpa using this

theorem derivation_aeval_eq_sum_pderiv41 (d : Derivation ℚ K K) (y : Fin 5 → K) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricNorm d y n) (b : FiveVarPoly ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : FiveVarPoly ℚ) = algebraMap ℚ (FiveVarPoly ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := deriv_coord_decomposition d y hDistLe n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem derivation_truncated_ev (d : Derivation ℚ K K) (y : Fin 5 → K) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricNorm d y n) (t : K) (μ : ℕ) (u : PowerSeries (FiveVarPoly ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (deriveCoefficients (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (deriveCoefficients (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := FiveVarPoly ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (deriveCoefficients (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (deriveCoefficients (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_aeval_eq_sum_pderiv41 d y hDistLe n hn]
    simp only [deriveCoefficients, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := FiveVarPoly ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end IsDerivation

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem coeff_ev_eq_sum (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (FiveVarPoly ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, ev_add]

omit hQ in
def adjointProjector (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (adjustedDegree m k)

theorem bounded_natCast3 (n : ℕ) : DominatesIterates nu 0 (n : K) := by
  have := valuation_rat_nonneg nu hQ n; simpa using this

theorem truncated_transport_integral {y : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) {t : K} (ht : DominatesIterates nu 0 t) (μ : ℕ)
    (m k : Fin 3) : DominatesIterates nu 0 (adjointProjector y t μ m k) := valuation_ev_nonneg nu hQ hy ht μ _

theorem transport_vector_residual_bound {y q : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (hq : ∀ i, DominatesIterates nu 0 (q i))
    (ht : DominatesIterates nu 1 (q 0 - y 0)) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      DominatesIterates nu (μ + 1) (ev y (q 0 - y 0) μ (formalTaylorSeries (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : IsUltrametricNorm d y n) (hn' : IsUltrametricNorm d q n') (hnb : ∀ k, DominatesIterates nu (-N) (n k))
    (r : Fin 3) :
    DominatesIterates nu (μ - e - N) (∑ m, ((adjointProjector y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (parameterIndex3 r)))) := by
  set t := q 0 - y 0 with htDef2
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  have hqPos2 : q 0 = y 0 + t := by rw [htDef2]; ring
  set b : FiveVarPoly ℚ := X (parameterIndex3 r)
  have hcong := taylor_congr_of_parameter_congr nu hQ hy hq ht μ hμ hqPos2 hDistLe hrq hg
  have hDerivativeCongr := hd _ _ (hcong b)
  have hqAux : ∀ f, DominatesIterates nu 0 f → DominatesIterates nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hTwoLeX2 := bounded_mul67 nu (hqAux _ (hq 0)) (hcong (D ℚ b))
  have hWeightedDiffDominates : ∀ k, DominatesIterates nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, adjustedDegree m k * formalTaylorSeries (V ℚ m b)) -
      ∑ m, adjointProjector y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine bounded_mul67 nu (hnb k) ?_
    rw [coeff_ev_eq_sum, ← Finset.sum_sub_distrib]
    refine bounded_sum27 nu _ _ _ fun m _ => ?_
    have e : ev y t μ (adjustedDegree m k * formalTaylorSeries (V ℚ m b)) - adjointProjector y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (adjustedDegree m k * formalTaylorSeries (V ℚ m b)) - ev y t μ (adjustedDegree m k) * ev y t μ (formalTaylorSeries (V ℚ m b))) +
        adjointProjector y t μ m k * (ev y t μ (formalTaylorSeries (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [adjointProjector, Matrix.of_apply]; ring
    rw [e]
    exact bounded_add8 nu (ev_mul nu hQ hy ht μ _ _) (by simpa using bounded_mul67 nu (truncated_transport_integral nu hQ hy hPos12 μ m k) (hcong _))
  have hMuEq4 : DominatesIterates nu 0 ((μ : K) + 1) := by
    have := bounded_natCast3 nu hQ (μ + 1); push_cast at this; exact this
  have LogarithmicDerivationFrames : DominatesIterates nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (formalTaylorSeries b)) * t ^ μ)) :=
    bounded_mul67 nu (hqAux _ hPos12) (bounded_mul67 nu (bounded_mul67 nu hMuEq4 (bounded_aeval4 nu hQ hy _)) (upper_tail_pow nu ht μ))
  have hTaylorEvalBound := derivation_truncated_ev d y hDistLe n hn t μ (formalTaylorSeries b)
  have hQEvalBound := derivation_aeval_eq_sum_pderiv41 d q hrq n' hn' b
  obtain ⟨hLeftRewrite, hRightRewrite⟩ := formalTaylor_derivative_compat b
  rw [hLeftRewrite, hRightRewrite] at hTaylorEvalBound
  have hTaylorExpansion : ∀ k, deriveCoefficients (V ℚ k) (formalTaylorSeries b) = ∑ m, adjustedDegree m k * formalTaylorSeries (V ℚ m b) := fun k => taylor_derivation_transport k b
  simp only [hTaylorExpansion] at hTaylorEvalBound
  have hdt : d t = d (q 0) - d (y 0) := by rw [htDef2, map_sub]
  have key : (∑ m, ((adjointProjector y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (formalTaylorSeries b) - aeval q b) - d (q 0) * (ev y t μ (formalTaylorSeries (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, adjustedDegree m k * formalTaylorSeries (V ℚ m b)) - ∑ m, adjointProjector y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (formalTaylorSeries b)) * t ^ μ) := by
    rw [map_sub, hTaylorEvalBound, hQEvalBound]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine bounded_add8 nu (bounded_sub8 nu (bounded_sub8 nu (bounded_mono232 nu (by omega) hDerivativeCongr) (bounded_mono232 nu (by omega) hTwoLeX2))
    (bounded_sum27 nu _ _ _ fun k _ => bounded_mono232 nu (by omega) (hWeightedDiffDominates k))) (bounded_mono232 nu (by push_cast; omega) LogarithmicDerivationFrames)

theorem aeval_connection_eq_legendre {y : Fin 5 → K} (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (polynomialConnectionMatrix ℚ i j) = legendreConnectionMatrix (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at hDistLe; exact zero_ne_one hDistLe
  have ha : CyclicIsogenyBounds.a (y 0) = y 1 := by
    rw [CyclicIsogenyBounds.a, eq_comm, eq_div_iff h0]; linear_combination hDistLe
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hDistLe / 2
  fin_cases i <;> fin_cases j <;> simp [polynomialConnectionMatrix, legendreConnectionMatrix, connectionMatrix, aVar, hFixedCone, lambdaVar, ha, hc]

omit hQ in
theorem V_kills_transport_entry (j : Fin 3) (m k : Fin 3) : deriveCoefficients (V ℚ j) (adjustedDegree m k) = 0 := by
  ext i
  simp [deriveCoefficients, adjustedDegree, Derivation.map_smul, vanish_transportMatrixIterate_entry]

theorem transport_equation_error_bound {y q : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (hq : ∀ i, DominatesIterates nu 0 (q i))
    (ht : DominatesIterates nu 1 (q 0 - y 0)) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      DominatesIterates nu (μ + 1) (ev y (q 0 - y 0) μ (formalTaylorSeries (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (d f))
    (n : Fin 3 → K) (hn : IsUltrametricNorm d y n) (m k : Fin 3) :
    DominatesIterates nu (μ - e) (d (adjointProjector y (q 0 - y 0) μ m k) -
      (d (q 0) • (legendreConnectionMatrix (q 0) * adjointProjector y (q 0 - y 0) μ) - d (y 0) • (adjointProjector y (q 0 - y 0) μ * legendreConnectionMatrix (y 0))) m k) := by
  set t := q 0 - y 0 with htDef2
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  have hqPos2 : q 0 = y 0 + t := by rw [htDef2]; ring
  have hcong := taylor_congr_of_parameter_congr nu hQ hy hq ht μ hμ hqPos2 hDistLe hrq hg
  have hqAux : ∀ f, DominatesIterates nu 0 f → DominatesIterates nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := derivation_truncated_ev d y hDistLe n hn t μ (adjustedDegree m k)
  have h1f := congrFun (congrFun transport_right_equation m) k
  have hEntryEq := congrFun (congrFun transport_left_equation m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f hEntryEq
  have hDerivativeEq : deriveCoefficients (D ℚ) (adjustedDegree m k) = PowerSeries.derivative (R := FiveVarPoly ℚ) (adjustedDegree m k) -
      (adjustedDegree * (polynomialConnectionMatrix ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [V_kills_transport_entry] at hE
  have hEvalZero3 : ev y t μ 0 = 0 := by simp [ev]
  rw [hDerivativeEq, hEntryEq] at hE
  simp only [hEvalZero3, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((adjustedDegree * (polynomialConnectionMatrix ℚ).map PowerSeries.C) m k) = (adjointProjector y t μ * legendreConnectionMatrix (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply, ev_mul_C, adjointProjector,
      Matrix.of_apply, aeval_connection_eq_legendre nu hQ hDistLe]
  have hB : DominatesIterates nu (μ + 1) (ev y t μ (((polynomialConnectionMatrix ℚ).map formalTaylorSeries * adjustedDegree) m k) - (legendreConnectionMatrix (q 0) * adjointProjector y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply]
    have hr : ∀ r : Fin 3, DominatesIterates nu (μ + 1) (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m r) * adjustedDegree r k) -
        legendreConnectionMatrix (q 0) m r * adjointProjector y t μ r k) := by
      intro r
      have e : ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m r) * adjustedDegree r k) - legendreConnectionMatrix (q 0) m r * adjointProjector y t μ r k =
          (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m r) * adjustedDegree r k) - ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m r)) * ev y t μ (adjustedDegree r k)) +
          adjointProjector y t μ r k * (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m r)) - aeval q (polynomialConnectionMatrix ℚ m r)) := by
        rw [aeval_connection_eq_legendre nu hQ hrq]; simp only [adjointProjector, Matrix.of_apply]; ring
      rw [e]
      exact bounded_add8 nu (ev_mul nu hQ hy ht μ _ _)
        (by simpa using bounded_mul67 nu (truncated_transport_integral nu hQ hy hPos12 μ r k) (hcong _))
    have e2 : ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 0) * adjustedDegree 0 k) + ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 1) * adjustedDegree 1 k) +
        ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 2) * adjustedDegree 2 k) -
        (legendreConnectionMatrix (q 0) m 0 * adjointProjector y t μ 0 k + legendreConnectionMatrix (q 0) m 1 * adjointProjector y t μ 1 k + legendreConnectionMatrix (q 0) m 2 * adjointProjector y t μ 2 k) =
        (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 0) * adjustedDegree 0 k) - legendreConnectionMatrix (q 0) m 0 * adjointProjector y t μ 0 k) +
        (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 1) * adjustedDegree 1 k) - legendreConnectionMatrix (q 0) m 1 * adjointProjector y t μ 1 k) +
        (ev y t μ (formalTaylorSeries (polynomialConnectionMatrix ℚ m 2) * adjustedDegree 2 k) - legendreConnectionMatrix (q 0) m 2 * adjointProjector y t μ 2 k) := by ring
    rw [e2]
    exact bounded_add8 nu (bounded_add8 nu (hr 0) (hr 1)) (hr 2)
  have hMuEq4 : DominatesIterates nu 0 ((μ : K) + 1) := by
    have := bounded_natCast3 nu hQ (μ + 1); push_cast at this; exact this
  have LogarithmicDerivationFrames : DominatesIterates nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (adjustedDegree m k)) * t ^ μ)) :=
    bounded_mul67 nu (hqAux _ hPos12) (bounded_mul67 nu (bounded_mul67 nu hMuEq4 (bounded_aeval4 nu hQ hy _)) (upper_tail_pow nu ht μ))
  have hTwoLeX2 := bounded_mul67 nu (hqAux _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [htDef2, map_sub]
  have key : d (adjointProjector y t μ m k) - (d (q 0) • (legendreConnectionMatrix (q 0) * adjointProjector y t μ) - d (y 0) • (adjointProjector y t μ * legendreConnectionMatrix (y 0))) m k =
      d (q 0) * (ev y t μ (((polynomialConnectionMatrix ℚ).map formalTaylorSeries * adjustedDegree) m k) - (legendreConnectionMatrix (q 0) * adjointProjector y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (adjustedDegree m k)) * t ^ μ) := by
    have hP : adjointProjector y t μ m k = ev y t μ (adjustedDegree m k) := rfl
    rw [hP, hE, ev_substitution, hA, ← hEntryEq, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact bounded_sub8 nu (bounded_mono232 nu (by omega) hTwoLeX2) (bounded_mono232 nu (by push_cast; omega) LogarithmicDerivationFrames)

omit hQ in
theorem transport_entry_quadratic_expansion {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, adjointProjector y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (adjustedDegree 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := transport_entry_initial_coeffs
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (adjustedDegree 0 2)) * t ^ j, ?_, by simp⟩
  simp only [adjointProjector, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (adjustedDegree 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (adjustedDegree 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [aVar]
  ring

end Core

section LogRadicalBoundOfCertificateAndPrimeSelection
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem quotient_regular_of_nonvanishing {k L : ℤ} {a x : K} (h : DominatesIterates nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    DominatesIterates nu (k - L) x := by
  unfold DominatesIterates at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def valuationSubring4 : Subring K where
  carrier := {x | DominatesIterates nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using bounded_mul67 nu ha hb
  one_mem' := ordGe_zero_one nu
  add_mem' := fun ha hb => bounded_add8 nu ha hb
  zero_mem' := bounded_zero8 nu 0
  neg_mem' := fun ha => bounded_neg7 nu ha

omit [CharZero K] in
theorem det_adjugate_integral (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, DominatesIterates nu 0 (M i j)) :
    DominatesIterates nu 0 M.det ∧ ∀ i j, DominatesIterates nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (valuationSubring4 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (valuationSubring4 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem det_adjugate_valuation_bounds (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, DominatesIterates nu (-A) (M i j)) :
    DominatesIterates nu (-(3 * A)) M.det ∧ ∀ i j, DominatesIterates nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, DominatesIterates nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := bounded_mul67 nu (show DominatesIterates nu A (π ^ A) by unfold DominatesIterates; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := det_adjugate_integral nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := quotient_regular_of_nonvanishing nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := quotient_regular_of_nonvanishing nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem legendre_connection_integral {y : Fin 5 → K} (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : DominatesIterates nu 0 (y 1))
    (i j : Fin 3) : DominatesIterates nu 0 (legendreConnectionMatrix (y 0) i j) := by
  rw [← aeval_connection_eq_legendre nu hQ hDistLe]
  have h2 : DominatesIterates nu 0 (2 : K) := by simpa using bounded_natCast3 nu hQ 2
  have hh : DominatesIterates nu 0 (1 / 2 : K) := by simpa using valuation_rat_nonneg nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hDistLe / 2
  have hh' : DominatesIterates nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [polynomialConnectionMatrix, connectionMatrix, aVar, hFixedCone, lambdaVar, hc] <;> (first | exact bounded_zero8 nu 0 | exact hy1 | exact bounded_neg7 nu hh' | exact bounded_neg7 nu (ordGe_zero_one nu) | simpa using bounded_mul67 nu h2 hy1)

include hQ in
theorem covariant_transport_error_step {ackermannBound2 : Type} [Field ackermannBound2] [Algebra ackermannBound2 K] (hInvol : Derivation ackermannBound2 K K)
    {y q : Fin 5 → K} (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : DominatesIterates nu 0 (y 1)) (hqLower : DominatesIterates nu 0 (q 1)) (hy0 : DominatesIterates nu 0 (y 0)) (hqPos2 : DominatesIterates nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, DominatesIterates nu 0 (P i j)) (e A Label2 μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (hInvol f))
    (hP : ∀ m k, DominatesIterates nu μ' (hInvol (P m k) - (hInvol (q 0) • (legendreConnectionMatrix (q 0) * P) - hInvol (y 0) • (P * legendreConnectionMatrix (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, DominatesIterates nu (-A) (m i)) (hmm : ∀ i, DominatesIterates nu Label2 (m' i - (P.mulVec m) i))
    (hK : Label2 ≤ μ' - A) :
    (∀ i, DominatesIterates nu (Label2 - e) (delta5 hInvol (q 0) m' i - (P.mulVec (delta5 hInvol (y 0) m)) i)) ∧
      (∀ i, DominatesIterates nu (-(A + e)) (delta5 hInvol (y 0) m i)) := by
  have hqAux : ∀ f, DominatesIterates nu 0 f → DominatesIterates nu (-e) (hInvol f) := fun f hf => by simpa using hd 0 f hf
  have hB := legendre_connection_integral nu hQ hDistLe hy1
  have hB' := legendre_connection_integral nu hQ hrq hqLower
  constructor
  · intro i
    have key : delta5 hInvol (q 0) m' i - (P.mulVec (delta5 hInvol (y 0) m)) i =
        hInvol (m' i - (P.mulVec m) i) - hInvol (q 0) * ∑ r, legendreConnectionMatrix (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (hInvol (P i r) - (hInvol (q 0) • (legendreConnectionMatrix (q 0) * P) - hInvol (y 0) • (P * legendreConnectionMatrix (y 0))) i r) * m r := by
      simp only [delta5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine bounded_add8 nu (bounded_sub8 nu (hd _ _ (hmm i)) ?_) (bounded_sum27 nu _ _ _ fun r _ => ?_)
    · have := bounded_mul67 nu (hqAux _ hqPos2) (bounded_sum27 nu Finset.univ _ (0 + Label2) fun r _ => bounded_mul67 nu (hB' i r) (hmm r))
      exact bounded_mono232 nu (by omega) this
    · exact bounded_mono232 nu (by omega) (bounded_mul67 nu (hP i r) (hm r))
  · intro i
    simp only [delta5]
    refine bounded_sub8 nu (bounded_mono232 nu (by omega) (hd (-A) _ (hm i))) ?_
    have := bounded_mul67 nu (hqAux _ hy0) (bounded_sum27 nu Finset.univ _ (0 + -A) fun r _ => bounded_mul67 nu (hB i r) (hm r))
    exact bounded_mono232 nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (valuation_bound_of_eq nu (by simp [Matrix.mulVec, dotProduct]) this)

end LogRadicalBoundOfCertificateAndPrimeSelection

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem bound_of_sq_mul_nonpositive_valuation {k : ℤ} {T : ℕ} {t w : K} (h : DominatesIterates nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ DominatesIterates nu 1 w) : k ≤ 2 * T := by
  unfold DominatesIterates at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem exists_exact_twisted_quadratics {ackermannBound2 : Type} [Field ackermannBound2] [Algebra ackermannBound2 K] (hInvol : Derivation ackermannBound2 K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, DominatesIterates nu 0 (y i)) (hq : ∀ i, DominatesIterates nu 0 (q i))
    (ht : DominatesIterates nu 1 (q 0 - y 0)) (hDistLe : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      DominatesIterates nu (μ + 1) (ev y (q 0 - y 0) μ (formalTaylorSeries (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑hInvol) (e N L T detBound2 valBound : ℕ)
    (hd : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (d f))
    (hdlBounded : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (dl f))
    (n n' norm_mul_le_of_norm_le_one : Fin 3 → K) (hn : IsUltrametricNorm d y n) (hn' : IsUltrametricNorm d q n') (hnl : IsUltrametricNorm dl y norm_mul_le_of_norm_le_one)
    (hnb : ∀ k, DominatesIterates nu (-N) (n k)) (hL : nu (aeval q (HasSecondDerivAtZero ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (hDetAux : (covariantDerivativeMatrix hInvol (y 0) n).det ≠ 0) (hDetEval : nu (covariantDerivativeMatrix hInvol (y 0) n).det ≤ (detBound2 : WithTop ℤ))
    (hExpansion : ∀ r, ((covariantDerivativeMatrix hInvol (y 0) n).det • delta5 hInvol (q 0) (delta5 hInvol (q 0) (delta5 hInvol (q 0) n')) -
        (covariantDerivativeMatrix hInvol (q 0) n').mulVec ((covariantDerivativeMatrix hInvol (y 0) n).adjugate.mulVec
          (delta5 hInvol (y 0) (delta5 hInvol (y 0) (delta5 hInvol (y 0) n))))) r ≠ 0 →
        nu (((covariantDerivativeMatrix hInvol (y 0) n).det • delta5 hInvol (q 0) (delta5 hInvol (q 0) (delta5 hInvol (q 0) n')) -
        (covariantDerivativeMatrix hInvol (q 0) n').mulVec ((covariantDerivativeMatrix hInvol (y 0) n).adjugate.mulVec
          (delta5 hInvol (y 0) (delta5 hInvol (y 0) (delta5 hInvol (y 0) n))))) r) ≤ (valBound : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map hInvol = hInvol (q 0) • (legendreConnectionMatrix (q 0) * Ψ) - hInvol (y 0) • (Ψ * legendreConnectionMatrix (y 0)) → Ψ 0 2 = 0)
    (hPowLe : 2 * T + detBound2 + valBound + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with htDef2
  have hPos12 : DominatesIterates nu 0 t := bounded_mono232 nu (by norm_num) ht
  set P := adjointProjector y t μ with hPEq
  have hP0 : ∀ i j, DominatesIterates nu 0 (P i j) := truncated_transport_integral nu hQ hy hPos12 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (parameterIndex3 r))) with hCast2
  have hWEntriesDominate : ∀ i j, DominatesIterates nu 0 (W i j) := fun i j => bounded_aeval4 nu hQ hq _
  have hDetW : W.det = 24 * aeval q (HasSecondDerivAtZero ℚ) := by
    have hWMap : W = (aeval q).toRingHom.mapMatrix (parameterDerivativeMatrix ℚ) := by ext i j; rfl
    rw [hWMap, ← RingHom.map_det, parameter_matrix_det_eq ℚ]; simp
  have hDetValuationLe : nu W.det ≤ (L : WithTop ℤ) := by
    rw [hDetW, nu.map_mul]
    have hValuationTwentyFour : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [hValuationTwentyFour, zero_add]; exact hL
  have h1 := transport_vector_residual_bound nu hQ hy hq ht hDistLe hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, DominatesIterates nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have hDetSmulCoord : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : DominatesIterates nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [hDetSmulCoord]
      exact bounded_sum27 nu _ _ _ fun r _ =>
        bounded_mono232 nu (by omega) (bounded_mul67 nu (h1 r) ((det_adjugate_integral nu W hWEntriesDominate).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := bounded_neg7 nu (quotient_regular_of_nonvanishing nu hs hDetValuationLe)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, DominatesIterates nu ((μ : ℤ) - e)
      (hInvol (P m k) - (hInvol (q 0) • (legendreConnectionMatrix (q 0) * P) - hInvol (y 0) • (P * legendreConnectionMatrix (y 0))) m k) := by
    intro m k
    have := transport_equation_error_bound nu hQ hy hq ht hDistLe hrq μ (by omega) hg dl e (by omega) hdlBounded norm_mul_le_of_norm_le_one hnl m k
    rw [hdl] at this; exact this
  have hDerivVal2 : ∀ (k : ℤ) (f : K), DominatesIterates nu k f → DominatesIterates nu (k - e) (hInvol f) := by rw [← hdl]; exact hdlBounded
  have hy1 := hy 1; have hqLower := hq 1; have hy0 := hy 0; have hqPos2 := hq 0
  obtain ⟨c1, hBoundAtN⟩ := covariant_transport_error_step nu hQ hInvol hDistLe hrq hy1 hqLower hy0 hqPos2 P hP0 e N _ _ (by omega) hDerivVal2 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, hBoundAtNAddE⟩ := covariant_transport_error_step nu hQ hInvol hDistLe hrq hy1 hqLower hy0 hqPos2 P hP0 e (N + e) _ _ (by omega) hDerivVal2 hP
    _ _ hBoundAtN c1 (by omega)
  obtain ⟨hStepAtNAddTwoE, hBoundAtNAddTwoE⟩ := covariant_transport_error_step nu hQ hInvol hDistLe hrq hy1 hqLower hy0 hqPos2 P hP0 e (N + e + e) _ _ (by omega)
    hDerivVal2 hP _ _ hBoundAtNAddE c2 (by omega)
  set yDerivativeMatrix := covariantDerivativeMatrix hInvol (y 0) n
  set qDerivativeMatrix := covariantDerivativeMatrix hInvol (q 0) n'
  set v := delta5 hInvol (y 0) (delta5 hInvol (y 0) (delta5 hInvol (y 0) n))
  set v' := delta5 hInvol (q 0) (delta5 hInvol (q 0) (delta5 hInvol (q 0) n'))
  set E := qDerivativeMatrix - P * yDerivativeMatrix with hE
  have hPN : ∀ i j, (P * yDerivativeMatrix) i j = (P.mulVec (![n, delta5 hInvol (y 0) n, delta5 hInvol (y 0) (delta5 hInvol (y 0) n)] j)) i := by
    intro i j; simp [yDerivativeMatrix, covariantDerivativeMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have hEntryVal : ∀ i j, DominatesIterates nu (-(A2 : ℕ)) (yDerivativeMatrix i j) := by
    intro i j
    fin_cases j
    · simpa [yDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by push_cast; omega) (hnb i)
    · simpa [yDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by push_cast; omega) (hBoundAtN i)
    · simpa [yDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by push_cast; omega) (hBoundAtNAddE i)
  have hEEntriesDominate : ∀ i j, DominatesIterates nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [qDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by omega) (hK0 i)
    · simpa [qDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by omega) (c1 i)
    · simpa [qDerivativeMatrix, covariantDerivativeMatrix] using bounded_mono232 nu (by omega) (c2 i)
  obtain ⟨hValuationEstimate, hAuxValuationEstimate⟩ := det_adjugate_valuation_bounds nu π hπ A2 yDerivativeMatrix hEntryVal
  have hDetSub : yDerivativeMatrix.det • v' - qDerivativeMatrix.mulVec (yDerivativeMatrix.adjugate.mulVec v) =
      yDerivativeMatrix.det • (v' - P.mulVec v) - E.mulVec (yDerivativeMatrix.adjugate.mulVec v) := by
    have hN' : qDerivativeMatrix = E + P * yDerivativeMatrix := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v yDerivativeMatrix, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have hDetSmul : yDerivativeMatrix.det • v' = qDerivativeMatrix.mulVec (yDerivativeMatrix.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra hNonzero
    have hIterateBound : DominatesIterates nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((yDerivativeMatrix.det • v' - qDerivativeMatrix.mulVec (yDerivativeMatrix.adjugate.mulVec v)) r) := by
      rw [hDetSub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine bounded_sub8 nu ?_ ?_
      · exact bounded_mono232 nu (by push_cast; omega) (bounded_mul67 nu hValuationEstimate (hStepAtNAddTwoE r))
      · simp only [Matrix.mulVec, dotProduct]
        refine bounded_sum27 nu _ _ _ fun j _ => ?_
        refine bounded_mono232 nu (by push_cast; omega) (bounded_mul67 nu (hEEntriesDominate r j) (bounded_sum27 nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => bounded_mul67 nu (hAuxValuationEstimate j s) (hBoundAtNAddTwoE s)))
    have hle := hExpansion r hNonzero
    have := le_trans hIterateBound hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ valBound := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have hDerivativeMatrixRelation := covariant_change_of_basis_formula ackermannBound2 K hInvol (y 0) (q 0) n n' hDetAux hDetSmul
  have hz := hM2 _ hDerivativeMatrixRelation
  have hU : IsUnit yDerivativeMatrix.det := isUnit_iff_ne_zero.mpr hDetAux
  have hPs : qDerivativeMatrix * yDerivativeMatrix⁻¹ = E * yDerivativeMatrix⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have hEMul : yDerivativeMatrix.det * (E * yDerivativeMatrix⁻¹) 0 2 = (E * yDerivativeMatrix.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ hDetAux, one_mul]
  have hdP : DominatesIterates nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (yDerivativeMatrix.det * P 0 2) := by
    have e1 : yDerivativeMatrix.det * P 0 2 = -(E * yDerivativeMatrix.adjugate) 0 2 := by
      rw [← hEMul]; linear_combination yDerivativeMatrix.det * hz
    rw [e1]
    refine bounded_neg7 nu ?_
    simp only [Matrix.mul_apply]
    exact bounded_sum27 nu _ _ _ fun r _ => by
      exact_mod_cast bounded_mul67 nu (hEEntriesDominate 0 r) (hAuxValuationEstimate r 2)
  have hDerivativeValuation := quotient_regular_of_nonvanishing nu hdP hDetEval
  obtain ⟨s, hs, hSApprox⟩ := transport_entry_quadratic_expansion (y := y) t μ hμ
  have hs0 : DominatesIterates nu 0 s := by
    rw [hSApprox]; exact bounded_sum27 nu _ _ _ fun j _ => by
      simpa using bounded_mul67 nu (bounded_aeval4 nu hQ hy _) (by simpa using upper_tail_pow nu hPos12 j)
  have hw : ¬ DominatesIterates nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : DominatesIterates nu 1 (y 1 ^ 2) := by
      have := bounded_sub8 nu h (show DominatesIterates nu 1 (t * s) by simpa using bounded_mul67 nu ht hs0)
      simpa using this
    have hc : DominatesIterates nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : DominatesIterates nu 0 (2 : K) := by simpa using bounded_natCast3 nu hQ 2
      simpa using bounded_mul67 nu (bounded_mul67 nu h2' hy0) (bounded_sub8 nu hy0 (ordGe_zero_one nu))
    have := bounded_mul67 nu h2 (upper_tail_pow nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * hDistLe
    rw [h1] at this
    unfold DominatesIterates at this; rw [nu.map_one] at this
    have hOneLeZero : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp hOneLeZero) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at hDerivativeValuation
  have := bound_of_sq_mul_nonpositive_valuation nu hDerivativeValuation hT hw
  push_cast [A2] at this
  omega

end Final

end

end CyclicIsogenyBounds.M.TaylorTransportBounds
