/- Reading edition
Bounds the number of qualifying integers up to X by an explicit multiple of X^(1−η) when
sufficiently separated triples are excluded within intervals of length m^η.
-/

module
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions
public import P.Arithmetic.C.CountingWithoutSeparatedTriples

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

open ArithmeticCore.PolynomialValues2.SeparatedTripleDensityBound

theorem count_le_of_no_short_triples : CountBoundOfTripleExclusion := by
  intro P η l₀ M hη hEtaSmall2 hP X
  classical
  set K := 2 * (l₀ + 1) with hKEq
  set X₀ := 2 * M + 2 with hXZeroEq
  have hFormulaEq : (spacingCountConstant l₀ M : ℝ) = 20 * (K : ℝ) + 2 * X₀ := by
    simp only [hKEq, hXZeroEq, spacingCountConstant]; push_cast; ring
  rw [hFormulaEq]
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have hBase4 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have hXZero : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have hIntegralAux := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨hIntegralAux.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, hIntegralAux.2⟩, hm'.2⟩
      have hLow4 := ih (X / 2) hY
      have hInd2 := card_upper_half_le_rpow P η l₀ M hη hEtaSmall2 hP (X := X) hX
      have hHalf2 := half_rpow_one_sub_le hEtaSmall2 X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have hPowBound8 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
