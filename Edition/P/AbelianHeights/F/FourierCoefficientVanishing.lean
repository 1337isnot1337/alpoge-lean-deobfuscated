/- Reading edition
Bounds admissible frequency entries by their trace and shows finiteness of bounded index
sets. Vanishing of Fourier coefficients below a trace bound passes to products, and
homogeneous forms have no other degrees.
-/

module
public import P.AbelianHeights.S.SiegelFourierCoefficientRecovery
public import P.AbelianHeights.F.FourierExpansionProductClosure
public import P.AbelianHeights.S.ScaleGradingOfSiegelChartJacobians
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem abs_coeff_le_frequencyTrace {m : SymmetricIndex g → ℤ} (hm : isAdmissibleFrequency m) (p : SymmetricIndex g) :
    |m p| ≤ frequencyTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagonalSymmetricIndex j) := fun j => by
    have h := hm (diagonalSymmetricIndex j)
    change 2 * |m (diagonalSymmetricIndex j)| ≤ m (diagonalSymmetricIndex j) + m (diagonalSymmetricIndex j) at h
    linarith [abs_nonneg (m (diagonalSymmetricIndex j)), le_abs_self (m (diagonalSymmetricIndex j))]
  have hle : ∀ j, m (diagonalSymmetricIndex j) ≤ frequencyTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonalSymmetricIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem admissible_index_set_finite (D B : ℕ) :
    {q : {q : ℕ × (SymmetricIndex g → ℤ) | isAdmissibleFrequency q.2} |
      q.1.1 ≤ D ∧ frequencyTrace q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : SymmetricIndex g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((abs_coeff_le_frequencyTrace hm p).trans hB)⟩

private theorem frequency_trace_add (m m' : SymmetricIndex g → ℤ) :
    frequencyTrace (m + m') = frequencyTrace m + frequencyTrace m' := by
  simp [frequencyTrace, Finset.sum_add_distrib]

private theorem mul11 (M d d' : ℕ) (m m' : SymmetricIndex g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    homogeneousFourierTerm M (d + d') (m + m') x = homogeneousFourierTerm M d m x * homogeneousFourierTerm M d' m' x := by
  simp only [homogeneousFourierTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem fourier_coeff_mul_vanish_below_trace {M : ℕ} (hM : 0 < M) {F G : SiegelChartAlgebra g} (hF : hasAdmissibleFourierExpansion ⊤ M F)
    (hG : hasAdmissibleFourierExpansion ⊤ M G) {B : ℤ} (h : ∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m F = 0) :
    ∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, firstIdx, secondIdx, coeff, -, hCardSmall, hJProp, hGProperty⟩ := hG
  let S : Set (ℕ × (SymmetricIndex g → ℤ)) := {q | isAdmissibleFrequency q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + firstIdx i.2 ≤ D ∧ frequencyTrace (i.1.1.2 + secondIdx i.2) ≤ B}.Finite := by
    intro D B
    refine ((admissible_index_set_finite D B).prod (hJProp D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := frequency_trace_nonneg q.2
    have h2 := frequency_trace_nonneg (hCardSmall j)
    rw [frequency_trace_add] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : siegelChartOpen g,
      HasSum (fun i : S × J => fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * coeff i.2 *
        homogeneousFourierTerm M (i.1.1.1 + firstIdx i.2) (i.1.1.2 + secondIdx i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * coeff i.2 *
        homogeneousFourierTerm M (i.1.1.1 + firstIdx i.2) (i.1.1.2 + secondIdx i.2) x.1‖ := by
    intro x
    obtain ⟨hFBound, hFn⟩ := hF.has_sum_fourier_coeff_expansion hM x
    obtain ⟨hGHasSum, hGSupp⟩ := hGProperty x
    have hsupp : Function.support
        (fun q : ℕ × (SymmetricIndex g → ℤ) => fourierCoeffFunctional M q.1 q.2 F * homogeneousFourierTerm M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra hq2
      refine hq ?_
      change fourierCoeffFunctional M q.1 q.2 F * homogeneousFourierTerm M q.1 q.2 x.1 = 0
      rw [hF.fourier_coeff_eq_zero_of_inadmissible hM q.1 hq2, zero_mul]
    let termF : S → ℂ := fun q => fourierCoeffFunctional M q.1.1 q.1.2 F * homogeneousFourierTerm M q.1.1 q.1.2 x.1
    let termG : J → ℂ := fun j => coeff j * homogeneousFourierTerm M (firstIdx j) (secondIdx j) x.1
    have hHasSumF : HasSum termF (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr hFBound
    have hSummable7 : Summable fun q => ‖termF q‖ := hFn.subtype S
    have hProdTerm : ∀ i : S × J, fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * coeff i.2 *
        homogeneousFourierTerm M (i.1.1.1 + firstIdx i.2) (i.1.1.2 + secondIdx i.2) x.1 =
        fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * homogeneousFourierTerm M i.1.1.1 i.1.1.2 x.1 *
          (coeff i.2 * homogeneousFourierTerm M (firstIdx i.2) (secondIdx i.2) x.1) := by
      intro i
      rw [mul11]
      ring
    have hmul : HasSum (fun i : S × J => fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * homogeneousFourierTerm M i.1.1.1 i.1.1.2 x.1 *
        (coeff i.2 * homogeneousFourierTerm M (firstIdx i.2) (secondIdx i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := termF) (g := termG) hHasSumF hGHasSum (summable_mul_of_summable_norm (f := termF) (g := termG) hSummable7 hGSupp)
    have hnorm : Summable fun i : S × J => ‖fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * homogeneousFourierTerm M i.1.1.1 i.1.1.2 x.1 *
        (coeff i.2 * homogeneousFourierTerm M (firstIdx i.2) (secondIdx i.2) x.1)‖ := Summable.mul_norm (f := termF) (g := termG) hSummable7 hGSupp
    have hMulApply : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [hProdTerm, hMulApply]
    exact ⟨hmul, hnorm⟩
  rw [fourier_coeff_eq_tsum_matching (I := S × J) hM (fun i => (i.1.2 : isAdmissibleFrequency i.1.1.2).add (hCardSmall i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := frequency_trace_nonneg (hCardSmall i.2)
    have hProdEq := frequency_trace_add i.1.1.2 (secondIdx i.2)
    rw [hm] at hProdEq
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem fourier_coeff_eq_zero_of_other_degree {M : ℕ} (hM : 0 < M) {F : SiegelChartAlgebra g} {d : ℕ}
    (hF : hasAdmissibleFourierExpansion ⊤ M F) (hd : isHomogeneousInScale d F) {d' : ℕ} (h : d' ≠ d) (m : SymmetricIndex g → ℤ) :
    fourierCoeffFunctional M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with hcDef
  have hEvalEq : ∀ v : ℝ × (SymmetricIndex g → ℝ), fourierIntegrand M d' m F v =
      exp (c * v.1) * (f (symmetricMatrixOfCoordinates (torusChartPoint ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + diagImagShift g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, torusChartPoint_mem v⟩
    have hValueEq : holomorphicAlgebra.extend2 F (torusChartPoint v) = F.1 ⟨torusChartPoint v, torusChartPoint_mem v⟩ :=
      holomorphicAlgebra.extend_apply2 F ⟨_, torusChartPoint_mem v⟩
    have hExpEq : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, hcDef]
      congr 1
      ring
    rw [fourierIntegrand, hValueEq, hx, hExpEq]
    have hb : symmetricMatrixOfCoordinates (torusChartPoint v) = symmetricMatrixOfCoordinates (torusChartPoint ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (symmetricMatrixOfCoordinates (torusChartPoint v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), hcDef]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [fourierCoeffFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [hEvalEq]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : SymmetricIndex g → ℝ =>
      f (symmetricMatrixOfCoordinates (torusChartPoint ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + diagImagShift g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end ArithmeticCore.AbelianHeights2
