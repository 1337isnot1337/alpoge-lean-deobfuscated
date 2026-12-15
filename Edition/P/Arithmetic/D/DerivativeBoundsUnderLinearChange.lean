/- Reading edition
Tracks partial derivatives through an affine change of variables to two linear forms,
expands iterated directional derivatives binomially, and bounds iterated derivatives of
the transformed polynomial at integer points.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace QuadraticIrrationalStrip
open MvPolynomial

theorem pderiv_comm2 (p : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k h =>
    fin_cases k <;> simp [h] <;> ring

theorem aeval_pderiv_of_generators (L : Fin 2 → MvPolynomial (Fin 2) ℝ) (α β : ℝ)
    (hL : ∀ k, aeval L (pderiv 0 (X k : MvPolynomial (Fin 2) ℝ)) =
      α • pderiv 0 (L k) + β • pderiv 1 (L k))
    (g : MvPolynomial (Fin 2) ℝ) :
    aeval L (pderiv 0 g) = α • pderiv 0 (aeval L g) + β • pderiv 1 (aeval L g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]; abel
  | mul_X p k h =>
    rw [pderiv_mul, map_add, map_mul, map_mul, h, hL k]
    simp only [map_mul, aeval_X, pderiv_mul, smul_eq_C_mul]
    ring

theorem aeval_pderiv_linear_forms (a b a' b' α β : ℝ) (h0 : α - β * a = 1) (h1 : α - β * a' = 0)
    (g : MvPolynomial (Fin 2) ℝ) :
    aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b, X 0 - C a' * X 1 - C b']
        (pderiv 0 g) =
      α • pderiv 0 (aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b,
        X 0 - C a' * X 1 - C b'] g) +
      β • pderiv 1 (aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b,
        X 0 - C a' * X 1 - C b'] g) := by
  refine aeval_pderiv_of_generators
    (![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] : Fin 2 → MvPolynomial (Fin 2) ℝ) α β ?_ g
  intro k
  fin_cases k
  · simp only [smul_eq_C_mul]
    simp only [Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, pderiv_X, Pi.single_eq_same, map_one,
      Matrix.cons_val_zero, map_sub, Derivation.leibniz, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, smul_eq_mul, mul_zero, derivation_C, add_zero, sub_zero, mul_one,
      zero_ne_one, zero_sub, mul_neg]
    rw [← C_mul, ← C_neg, ← C_add, ← C_1]
    congr 1
    linarith
  · simp only [smul_eq_C_mul]
    simp only [Fin.isValue, aeval_eq_bind₁, Fin.mk_one, pderiv_X, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, map_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, Pi.single_eq_same, Derivation.leibniz, smul_eq_mul, mul_zero, derivation_C, add_zero,
      sub_zero, mul_one, zero_ne_one, zero_sub, mul_neg]
    rw [← C_mul, ← C_neg, ← C_add, ← C_0]
    congr 1
    linarith

theorem aeval_iterate_pderiv (L : Fin 2 → MvPolynomial (Fin 2) ℝ) (α β : ℝ)
    (hD : ∀ g : MvPolynomial (Fin 2) ℝ,
      aeval L (pderiv 0 g) = α • pderiv 0 (aeval L g) + β • pderiv 1 (aeval L g))
    (m : ℕ) (g : MvPolynomial (Fin 2) ℝ) :
    aeval L ((pderiv 0)^[m] g) =
      ((α • (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap +
        β • (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap) ^ m) (aeval L g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', hD, ih, pow_succ', Module.End.mul_apply]
    simp

theorem directional_pow_expand (α β : ℝ) (m : ℕ) (g : MvPolynomial (Fin 2) ℝ) :
    ((α • (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap +
        β • (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap) ^ m) g =
      ∑ i ∈ Finset.range (m + 1),
        (α ^ i * β ^ (m - i) * (m.choose i : ℝ)) • (pderiv 0)^[i] ((pderiv 1)^[m - i] g) := by
  have hc : Commute (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap
      (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap :=
    LinearMap.ext fun p => pderiv_comm2 p
  rw [((hc.smul_left α).smul_right β).add_pow]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, smul_pow]
  simp only [Module.End.mul_apply, Module.End.natCast_apply, LinearMap.smul_apply,
    Module.End.pow_apply, map_nsmul, map_smul, Derivation.coeFn_coe]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  ring

theorem eval_aeval_comp (x : Fin 2 → ℝ) (L : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (q : MvPolynomial (Fin 2) ℝ) : eval x (aeval L q) = eval (fun i => eval x (L i)) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k h => rw [map_mul, map_mul, map_mul, h, aeval_X, eval_X]

theorem map_iterate_pderiv (k : Fin 2) (n : ℕ) (g : BinaryPolynomial2) :
    map (algebraMap ℚ ℝ) ((pderiv k)^[n] g) = (pderiv k)^[n] (map (algebraMap ℚ ℝ) g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pderiv_map]

theorem eval_map_eq_val (g : BinaryPolynomial2) (z : ℤ × ℤ) :
    eval ![(z.1 : ℝ), (z.2 : ℝ)] (map (algebraMap ℚ ℝ) g) = (val g z : ℝ) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [val, ev]
  | add p q hp hq =>
    simp only [val, ev, map_add, Rat.cast_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k h =>
    simp only [val, ev, map_mul, Rat.cast_mul, map_X, eval_X] at h ⊢
    rw [h]
    fin_cases k <;> simp

theorem iterate_pderiv_linear_forms_bound (f : BinaryPolynomial2) (F : MvPolynomial (Fin 2) ℝ) (a b a' b' : ℝ) (ha : a' ≠ a)
    (hF : map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F)
    (C ε : ℝ) (hC : 0 ≤ C) (z : ℤ × ℤ)
    (hz : ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C * budget z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (m : ℕ) :
    |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[m] F)| ≤
      ((|a'| + 1) / |a' - a| * C * budget z ^ (1 + ε)) ^ m * |(val f z : ℝ)| := by
  have hd : a' - a ≠ 0 := sub_ne_zero.mpr ha
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = a' / (a' - a) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (a' - a) := ⟨_, rfl⟩
  have h0 : α - β * a = 1 := by rw [hα, hβ]; field_simp
  have h1 : α - β * a' = 0 := by rw [hα, hβ]; field_simp; ring
  have hPoint4 : (![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] : Fin 2 → ℝ) =
      fun i => eval ![(z.1 : ℝ), (z.2 : ℝ)]
        ((![(X 0 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C a * X 1 - MvPolynomial.C b,
          X 0 - MvPolynomial.C a' * X 1 - MvPolynomial.C b']) i) := by
    ext i
    fin_cases i <;> simp
  have key : eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[m] F) =
      ∑ i ∈ Finset.range (m + 1), (α ^ i * β ^ (m - i) * (m.choose i : ℝ)) *
        (val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ) := by
    rw [hPoint4, ← eval_aeval_comp,
      aeval_iterate_pderiv _ α β (aeval_pderiv_linear_forms a b a' b' α β h0 h1) m F, ← hF,
      directional_pow_expand, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, ← map_iterate_pderiv, ← map_iterate_pderiv, eval_map_eq_val]
  have hA : 0 < budget z := by unfold budget; positivity
  have hV : 1 + |(z.2 : ℝ)| ≤ budget z := by unfold budget; linarith [abs_nonneg (z.1 : ℝ)]
  have hU : 1 + |(z.1 : ℝ)| ≤ budget z := by unfold budget; linarith [abs_nonneg (z.2 : ℝ)]
  have hK : 0 ≤ C * budget z ^ ε := mul_nonneg hC (Real.rpow_nonneg hA.le ε)
  have hw : ∀ i ∈ Finset.range (m + 1),
      |(val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ)| ≤
        (C * budget z ^ ε) ^ m * budget z ^ m * |(val f z : ℝ)| := by
    intro i hi
    have hMapAux4 : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : budget z ^ i * budget z ^ (m - i) = budget z ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hMapAux4]
    calc _ ≤ (C * budget z ^ ε) ^ (i + (m - i)) * (1 + |(z.2 : ℝ)|) ^ i *
          (1 + |(z.1 : ℝ)|) ^ (m - i) * |(val f z : ℝ)| := hz i (m - i)
      _ ≤ (C * budget z ^ ε) ^ (i + (m - i)) * budget z ^ i * budget z ^ (m - i) * |(val f z : ℝ)| := by
          have := pow_nonneg hK (i + (m - i))
          gcongr
      _ = (C * budget z ^ ε) ^ m * budget z ^ m * |(val f z : ℝ)| := by
          rw [Nat.add_sub_cancel' hMapAux4, ← e]
          ring
  have hs : |α| + |β| = (|a'| + 1) / |a' - a| := by
    rw [hα, hβ, abs_div, abs_div, abs_one, add_div]
  have hr : budget z ^ (1 + ε) = budget z * budget z ^ ε := by
    rw [Real.rpow_add hA, Real.rpow_one]
  rw [key]
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), |(α ^ i * β ^ (m - i) * (m.choose i : ℝ)) *
          (val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (|α| ^ i * |β| ^ (m - i) * (m.choose i : ℝ)) *
          ((C * budget z ^ ε) ^ m * budget z ^ m * |(val f z : ℝ)|) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hw i hi) (by positivity)
    _ = (|α| + |β|) ^ m * ((C * budget z ^ ε) ^ m * budget z ^ m * |(val f z : ℝ)|) := by
        rw [add_pow, Finset.sum_mul]
    _ = _ := by
        rw [hs, hr]
        simp only [mul_pow]
        ring

end QuadraticIrrationalStrip
end ArithmeticCore.Deduction2.BinaryValues2
