/- Reading edition
Combines derivative size estimates with monotonicity of a quartic growth function to
obtain a fourfold iterate bound under the inversion hypothesis.
-/

module
public import P.Consequences.I.IteratedDerivativeComplexityBounds
public import P.Consequences.I.ImplicitDerivativeRepresentationBounds
public import P.Consequences.I.IteratedDerivativeHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section Bounds

private lemma quartic_bound_monotone : Monotone arithmeticBound := fun a b h => by
  unfold arithmeticBound
  exact Nat.pow_le_pow_left (by omega) 4

private lemma succ_le_quartic_bound (x : ℕ) : x + 1 ≤ arithmeticBound x := by
  unfold arithmeticBound
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma implicitDerivativeBound_le_iterate (g : ℕ) :
    quinticConst g (implicitDerivativeSizeBound g) ≤ arithmeticBound^[4] (g + 1) := by
  have h4 : arithmeticBound^[4] (g + 1) =
      arithmeticBound (arithmeticBound (arithmeticBound (arithmeticBound (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = arithmeticBound (arithmeticBound (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : arithmeticBound g ≤ arithmeticBound (g + 1) := quartic_bound_monotone (by omega)
  have hGrowthLeR : arithmeticBound g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (succ_le_quartic_bound _))
  have hrR : arithmeticBound (arithmeticBound g) ≤ R := by
    rw [hR]
    exact quartic_bound_monotone hs1
  have hGAddTwoLeR : g + 2 ≤ R := by
    rw [hR]
    exact (succ_le_quartic_bound (g + 1)).trans ((Nat.le_succ _).trans (succ_le_quartic_bound _))
  have hR1 : 1 ≤ R := by omega
  have hRLeCube : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : implicitDerivativeSizeBound g ≤ R ^ 3 := by
    unfold implicitDerivativeSizeBound
    calc arithmeticBound (arithmeticBound g) * arithmeticBound g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR hGrowthLeR) hGAddTwoLeR
      _ = R ^ 3 := by ring
  unfold quinticConst
  have hx : g + implicitDerivativeSizeBound g + 1 ≤ 3 * R ^ 3 := by omega
  have hPowLeSuccPow : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + implicitDerivativeSizeBound g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) hPowLeSuccPow
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = arithmeticBound (arithmeticBound R) := by unfold arithmeticBound; ring

end Bounds

section RelativeExtension
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma degreeCompatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBBound, hAHeight, hBHeight, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBBound.trans hg,
    fun i j => (hAHeight i j).trans hH, fun j => (hBHeight j).trans hH, he⟩

private lemma bivariate_height_nonneg (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end RelativeExtension

theorem iterated_derivative_bounds_of_inverse : IteratedDerivativeBoundsReduction := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD hg2 hH hf m
  have hHNonneg : 0 ≤ H := (bivariate_height_nonneg P).trans hH
  have hIterateDegreeCompatible := degreeCompatible_iterate_derivation hD hHNonneg hf (degree_compatible_derivative_y hinv hP hD hg2 hH) m
  have hle := implicitDerivativeBound_le_iterate g
  refine degreeCompatible_mono hIterateDegreeCompatible (Nat.mul_le_mul_right _ hle) ?_
  have hLogSuccNonneg : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (quinticConst g (implicitDerivativeSizeBound g) : ℝ) ≤ (arithmeticBound^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end ArithmeticResults.Curves2
