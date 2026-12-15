/- Reading edition
Combines monic polynomial root estimates and bounds at infinite places to show that a
terminal sum-product state gives height below (b(b + 6) + 1) log X.
-/

import P.ExplicitBounds.H.HeightBoundAssemblyFramework
import Mathlib.RingTheory.Polynomial.RationalRoot

section

noncomputable section
namespace ArithBounds.Construction6
open Polynomial NumberField Height Module

private theorem norm_root_le_max_one_sum_norm {K : Type*} [NormedField K] {n : ℕ}
    (c : Fin n → K) {z : K} (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) :
    ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra! hlt
  have h1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := (le_max_right _ _).trans_lt hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by
            rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by
            simpa only [norm_mul, norm_pow] using
              norm_sum_le Finset.univ fun k : Fin (m + 1) ↦ c k * z ^ (k : ℕ)
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            gcongr with k
            exacts [h1.le, Nat.lt_succ_iff.mp k.isLt]
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have := mul_lt_mul_of_pos_right hS (pow_pos (zero_lt_one.trans h1) m)
    rw [← pow_succ'] at this
    linarith

private theorem eval_monic_eq_pow_add_sum {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic)
    {n : ℕ} (hn : p.natDegree = n) (x : R) :
    p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finsetSum, Finset.sum_range]

private theorem nat_abs_constant_coeff_le {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ coeffL1Norm P := by
  rw [MvPolynomial.constantCoeff_eq, coeffL1Norm]
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a ↦ (P.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

private theorem map_constant_coeff_eq_aeval_fin_zero (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ i.elim0)

private theorem abs_int_cast_le_of_nat_abs_le {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) :
    |(z : ℝ)| ≤ N := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

private theorem aeval_lmul_charpoly_eq_zero {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  simpa using LinearMap.congr_fun h 1

private theorem log_height_le_of_integral_infinite_bound {F : Type} [Field F] [NumberField F] {y : F}
    (hy : IsIntegral ℤ y) {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have hfin : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w ↦ by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [hfin, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _

def sumProductHeightFactor (b : ℕ) : ℕ := b * (b + 6) + 1

theorem ht_lt_of_sum_product_state_zero (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : SumProductState X b 0 d (charpolyCoefficients d x₀)) :
    StatementData.ht x₀ < (sumProductHeightFactor b : ℝ) * Real.log X := by
  classical
  set a := charpolyCoefficients d x₀ with ha
  set g := S.scale
  set E : ℝ := (X : ℝ) ^ b with hEEq
  have hOneLeE : 1 ≤ E := one_le_pow₀ (by exact_mod_cast (show 1 ≤ X by omega))
  have hENonneg : 0 ≤ E := zero_le_one.trans hOneLeE
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h ↦ by
    rw [hEEq]; exact_mod_cast abs_int_cast_le_of_nat_abs_le h
  have hBLeE : (b : ℝ) ≤ E := by
    rw [hEEq]; exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have hDLeE : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans hBLeE
  have hMulPowLeSucc : ∀ n, (d : ℝ) * E ^ n ≤ E ^ (n + 1) := fun n ↦ by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hDLeE (by positivity)
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (g : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l = m ∧ |(m : ℝ)| ≤ E ^ 2 := by
    intro i
    obtain ⟨hMonic13, ⟨hWeight, hWeightAux⟩, hRootEval5⟩ := S.hEntries2 i
    rw [← map_constant_coeff_eq_aeval_fin_zero, ← eval₂_map, ← aeval_def] at hRootEval5
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := hMonic13.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon hRootEval5
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    rw [← hm, aeval_def, ← eval_map,
      eval_monic_eq_pow_add_sum (hpmon.map (algebraMap ℤ ℚ)) rfl] at hRootEval5
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by rw [hn, hpmon.natDegree_map, hMonic13.natDegree_map]; exact hWeight
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      simpa [coeff_map] using congrArg (fun r : ℚ ↦ (r : ℝ)) hRootEval5
    refine (norm_root_le_max_one_sum_norm _ hR).trans (max_le (one_le_pow₀ hOneLeE) ?_)
    calc ∑ k : Fin n, ‖((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)‖
        ≤ ∑ _k : Fin n, E := Finset.sum_le_sum fun k _ ↦
          hXE ((nat_abs_constant_coeff_le _).trans (hWeightAux k).2)
      _ = n * E := by simp
      _ ≤ E ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans hBLeE) hENonneg
  choose m hRatioBound5 hmb using hm
  set c : Fin d → ℤ := fun l ↦ ∑ i, S.right l (.inr i) * m i with hcEq
  have hc : ∀ l, (g : ℚ) * a l = c l := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [S.inv.2.1, Matrix.one_apply]; split_ifs <;> simp
    have h1 : a l = ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * a l' := by
      calc a l = ∑ l', (if l = l' then (1 : ℚ) else 0) * a l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * a l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
            Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hcEq, Int.cast_sum,
      Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hRatioBound5 i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E ^ 4 := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [hcEq]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * E ^ 2 := by
          gcongr with i
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) hENonneg
      _ = d * E ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ E ^ 4 := hMulPowLeSucc 3
  have hχ : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (a k) * x₀ ^ (k : ℕ) = 0 := by
    have hMonic13 := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
    have h0 := aeval_lmul_charpoly_eq_zero x₀
    rw [aeval_def, ← eval_map, eval_monic_eq_pow_add_sum (hMonic13.map (algebraMap ℚ F))
      (by rw [hMonic13.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, ha, charpolyCoefficients] using h0
  have hg0 : (g : F) ≠ 0 := Int.cast_ne_zero.mpr S.hDenom3.1
  set c' : Fin d → ℤ := fun i ↦ g ^ (d - 1 - (i : ℕ)) * c i with hcPrimeEq
  have hz : ((g : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((g : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((g : F) * x₀) ^ (i : ℕ) =
        (g : F) ^ d * (algebraMap ℚ F (a i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hcF : (c i : F) = g * algebraMap ℚ F (a i) := by
        rw [← map_intCast (algebraMap ℚ F), ← hc i, map_mul, map_intCast]
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((g : F) * x₀) ^ (i : ℕ)
          = (g : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (a i) * x₀ ^ (i : ℕ)) := by
            simp only [hcPrimeEq, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ key i, ← Finset.mul_sum, mul_pow, ← mul_add, hχ,
      mul_zero]
  have hzint : IsIntegral ℤ ((g : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    simpa using hz
  have hCoeffNorm : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ (b + 4) := by
    intro i
    rw [Complex.norm_intCast, pow_add]
    simp only [hcPrimeEq, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg hENonneg _)
    calc |(g : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.hDenom3.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ hOneLeE (by omega)
  have hGXPlaceBound : ∀ v : InfinitePlace F, v ((g : F) * x₀) ≤ E ^ (b + 5) := by
    intro v
    rw [← v.norm_embedding_eq]
    have hRootEval5 : (v.embedding ((g : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((g : F) * x₀)) ^ (i : ℕ) = 0 := by
      simpa using congrArg v.embedding hz
    refine (norm_root_le_max_one_sum_norm _ hRootEval5).trans (max_le (one_le_pow₀ hOneLeE) ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ (b + 4) :=
          Finset.sum_le_sum fun i _ ↦ hCoeffNorm i
      _ = d * E ^ (b + 4) := by simp
      _ ≤ E ^ (b + 5) := hMulPowLeSucc _
  have hGPlaceBound : ∀ v : InfinitePlace F, v (g : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.hDenom3.2
  have hgint : IsIntegral ℤ (g : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F g))
  have hZHeightBound := log_height_le_of_integral_infinite_bound hzint (one_le_pow₀ hOneLeE) hGXPlaceBound
  have hGHeightBound := log_height_le_of_integral_infinite_bound hgint hOneLeE hGPlaceBound
  rw [hd, Real.log_pow] at hZHeightBound
  rw [hd] at hGHeightBound
  have hhx : logHeight₁ x₀ ≤ d * ((b + 6) * Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ ((g : F) * x₀ * (g : F)⁻¹) := by
          rw [mul_comm (g : F) x₀, mul_inv_cancel_right₀ hg0]
      _ ≤ logHeight₁ ((g : F) * x₀) + logHeight₁ (g : F) := by
          rw [← logHeight₁_inv (g : F)]; exact logHeight₁_mul_le _ _
      _ ≤ d * ((b + 5 : ℕ) * Real.log E) + d * Real.log E := add_le_add hZHeightBound hGHeightBound
      _ = d * ((b + 6) * Real.log E) := by push_cast; ring
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogXPos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hXHeightBound : StatementData.ht x₀ ≤ (b + 6) * (b * Real.log X) := by
    rw [← Real.log_pow, ← hEEq]
    unfold StatementData.ht
    rw [hd, div_le_iff₀ hDPos]
    linarith
  rw [sumProductHeightFactor]
  push_cast
  linarith

theorem exists_sum_product_height_bound : ForAllSufficientlyLargeMonotoneBounds TerminalStateHeightBound := by
  refine ⟨sumProductHeightFactor, fun G _ hG X b d F _ _ x₀ hd hX hb S ↦ ?_⟩
  refine (ht_lt_of_sum_product_state_zero X b d F x₀ hd hX hb S).trans_le ?_
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) hLogXNonneg

end ArithBounds.Construction6
