/- Reading edition
Bounds conductor exponents by two and the tame conductor logarithm by a sum over bad
places, then deduces a height conductor bound from a given height hypothesis.
-/

module

public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma conductorExp_zero_of_good {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : minDiscOrd2 v W = 0) : condExp2 v W = 0 := by
  simp [condExp2, h]

private lemma conductorExp_le_two (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp2 v W ≤ 2 := by
  unfold condExp2
  split_ifs <;> norm_num

private lemma logTameCond_le_sum {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, minDiscOrd2 v W = 0) :
    logTameCond2 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast conductorExp_le_two v W)
      (log_natCast_nonneg _)
  · intro v hWitness
    by_contra hMem
    exact hWitness (by simp [conductorExp_zero_of_good (hS v hMem)])

theorem height_conductor_bound_assembly : SecondaryThirdOfSharpCompanion := by
  intro A hH d F _ _ hd S W hΔ hS
  have hIndexJ := hH d 0 F hd W hΔ
  have hSixAddOne : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [hSixAddOne] at hIndexJ
  have hT := logTameCond_le_sum hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((goodReductionConstant A d : ℕ) : ℝ) = (jHeightConstant A d 0 : ℝ) := rfl
  have h7 : 7 * logTameCond2 W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * logTameCond2 W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end ArithmeticResults
