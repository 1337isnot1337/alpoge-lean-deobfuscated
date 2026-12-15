/- Reading edition
Extends a canonical height lower bound for large curves to all primitive short models
using finiteness of bounded coefficients and positivity away from torsion.
-/

module
public import P.Consequences.C.CanonicalHeightLowerBoundAssembly
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace ArithmeticResults

open Real Filter Topology WeierstrassCurve

private lemma short_curve_height_nonneg (A B : ℤ) : 0 ≤ shortCurveHeight A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma point_height_nonneg (hL : CanonicalHeightConvergence) {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0)
    (P : ShortCurvePoint A B) : 0 ≤ canonicalHeight4 P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma finite_pairs_below_curve_height (J₀ : ℝ) : {p : ℤ × ℤ | shortCurveHeight p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : shortCurveHeight a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma eventually_le_height_of_nontorsion (hL : CanonicalHeightConvergence) (hC : CanonicalNaiveHeightComparison)
    (hDataZ : CanonicalHeightZeroIffTorsion) {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → ε ≤ canonicalHeight4 P := by
  obtain ⟨C, hKeyIneq⟩ := hC
  let S : Set (ShortCurvePoint A B) := {P | ¬ IsOfFinAddOrder P ∧ canonicalHeight4 P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (shortWeierstrassCurve A B).toAffine (1 + C * shortCurveHeight A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (hKeyIneq A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * shortCurveHeight A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < canonicalHeight4 P := fun P hP ↦
    (point_height_nonneg hL hΔ P).lt_of_ne fun h ↦ hP.1 ((hDataZ A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ canonicalHeight4 P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε hLeOne hε2 P hP
  by_cases h : canonicalHeight4 P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem extend_large_curve_height_bound : ExtendLargeCurveBoundFromConvergence := by
  intro hL hC hDataZ hPrimeBound8
  obtain ⟨c₁, J₀, hc₁, hEstimate4⟩ := hPrimeBound8
  let I : Set (ℤ × ℤ) := {p | shortDiscriminantFactor p.1 p.2 ≠ 0 ∧ shortCurveHeight p.1 p.2 < J₀}
  have hI : I.Finite := (finite_pairs_below_curve_height J₀).subset fun p hp ↦ hp.2
  have hRealization : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : ShortCurvePoint p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ canonicalHeight4 P :=
    hI.eventually_all.2 fun p hp ↦ eventually_le_height_of_nontorsion hL hC hDataZ hp.1
  obtain ⟨m, hm, hmPos⟩ := (hRealization.and self_mem_nhdsWithin).exists
  have hmPositive : 0 < m := hmPos
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos hmPositive hK), fun A B hΔ hReductionBound P hP ↦ ?_⟩
  have hIndexJ := short_curve_height_nonneg A B
  by_cases hPowLe : J₀ ≤ shortCurveHeight A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hIndexJ).trans (hEstimate4 A B hΔ hReductionBound hPowLe P hP)
  · rw [not_le] at hPowLe
    calc min c₁ (m / max J₀ 1) * shortCurveHeight A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (hPowLe.le.trans (le_max_left _ _)) hIndexJ
            (div_pos hmPositive hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ canonicalHeight4 P := hm (A, B) ⟨hΔ, hPowLe⟩ P hP

end ArithmeticResults
