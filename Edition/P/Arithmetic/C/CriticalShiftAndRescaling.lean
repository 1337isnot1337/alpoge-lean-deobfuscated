/- Reading edition
Proves nearest critical-point shift assembly for power-series polynomials, monotonicity of
inverse factorial absolute values across Archimedean and non-Archimedean cases, and affine
rescaling of roots and critical distances via Hasse derivatives.
-/

import P.Arithmetic.P.PowerSeriesRootFactorizationBounds
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Algebra.Ring.Basic

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

namespace HasseCenterOfInvariantsAndCharpoly

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_constant_coeff_eq_zero2 {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem derivative_eq_mul_normalized_derivative (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * normalizedDerivative n g := by
  ext k
  rw [coeff_C_mul, normalizedDerivative, coeff_smul, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)),
        ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]

variable [CharZero L]

theorem normalized_derivative_monic_and_degree3 {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (normalizedDerivative n g).coeff k := by
    intro k; rw [← coeff_derivative, derivative_eq_mul_normalized_derivative n g, coeff_C_mul]
  have hle : (normalizedDerivative n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (normalizedDerivative n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

theorem coeff_mem_root_invariants_succ2 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) :
    g.coeff k ∈ recursiveCoeffs (n + 1) g := by
  simp only [recursiveCoeffs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)

theorem mem_root_invariants_of_normalized_deriv3 {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ recursiveCoeffs n (normalizedDerivative n g)) : s ∈ recursiveCoeffs (n + 1) g := by
  simp only [recursiveCoeffs, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_root_invariants_of_hasse_charpoly3 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n)
    {s : PowerSeries L}
    (hs : s ∈ recursiveCoeffs n (hasseDerivativeCompanionCharpoly n k g)) : s ∈ recursiveCoeffs (n + 1) g := by
  simp only [recursiveCoeffs, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end HasseCenterOfInvariantsAndCharpoly

open HasseCenterOfInvariantsAndCharpoly in
theorem shift_assembly : HasseCenterOfInvariantsAndCharpoly := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨hMemSet, hpd⟩ := normalized_derivative_monic_and_degree3 hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (normalizedDerivative n g) hMemSet hpd
    (fun s hs => hsym s (mem_root_invariants_of_normalized_deriv3 hs))
  have hFactor : ∀ k, hasseDerivativeCompanionCharpoly n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [hasseDerivativeCompanionCharpoly, hpb]
    exact hC _ n b _
  have hCoeffZero : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (hasseDerivativeCompanionCharpoly n k g) (Matrix.charpoly_monic _)
      (by rw [hasseDerivativeCompanionCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (mem_root_invariants_of_hasse_charpoly3 hk hs))
    have hEvalRoot : (hasseDerivativeCompanionCharpoly n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [hFactor k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at hEvalRoot
    obtain ⟨j, -, hj⟩ := hEvalRoot
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, hMinB⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have hTaylorMonic : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 →
      (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine coeff_eq_zero_of_constant_coeff_eq_zero2 hTaylorMonic (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeff_mem_root_invariants_succ2 hk)
    · rw [taylor_coeff]
      exact hCoeffZero k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) hTaylorMonic
          (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using hMinB 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have hDerivEq : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, derivative_eq_mul_normalized_derivative n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [hDerivEq, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hMinB (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [hFactor k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

namespace MaxOneInvAbsFactorialMonotone

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem abv_factorial_pos (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem abv_factorial_antitone_of_bounded (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmLeD : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmLeD
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem one_le_abv_nat_cast_of_not_bounded (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem one_le_abv_factorial_of_not_bounded (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_abv_nat_cast_of_not_bounded w h k.succ_pos) ih

end MaxOneInvAbsFactorialMonotone

open MaxOneInvAbsFactorialMonotone in
theorem max_one_inv_abs_factorial_mono : MaxOneInvAbsFactorialMonotone := by
  intro L _ _ w m d hmLeD
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (abv_factorial_pos w d) (abv_factorial_antitone_of_bounded w h hmLeD))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_abv_factorial_of_not_bounded w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (one_le_abv_factorial_of_not_bounded w h d))]

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
namespace RootRescalingAtNearestCriticalPoint
open Polynomial

variable {L : Type} [Field L]

theorem comp_affine_eq_taylor_comp_scale (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_comp_affine_eq_hasse_deriv_mul_pow (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [comp_affine_eq_taylor_comp_scale, comp_C_mul_X_coeff, taylor_coeff]

theorem eval_derivative_comp_affine (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem eval_comp_affine_one (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end RootRescalingAtNearestCriticalPoint

open Polynomial RootRescalingAtNearestCriticalPoint in
theorem rescaled_nearest_root : RootRescalingAtNearestCriticalPoint := by
  intro L _ w g x a hx hax hEval
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [eval_comp_affine_one, hx], ?_, ?_, ?_, coeff_comp_affine_eq_hasse_deriv_mul_pow g a (x - a)⟩
  · rw [eval_derivative_comp_affine]
    congr 2
    ring
  · intro h
    have := hEval x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [eval_derivative_comp_affine] at hb
    have hDerivativeEvalZero : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := hEval _ hDerivativeEvalZero
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end
