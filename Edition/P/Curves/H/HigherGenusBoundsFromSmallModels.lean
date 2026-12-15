/- Reading edition
Combines explicit section height estimates with small model bounds for curves of genus at
least two, using monotonicity of the arithmetic bound.
-/

import P.Curves.E.ExplicitCurveHeightCorollaries
import P.Curves.S.ShafarevichReductionToGeometricData
import P.Curves.F.FamilyDifferentialsAndHeightBounds

namespace ArithmeticCore.SmoothCurveData
open Module NumberField

theorem upper_bound2 {F : Type} [Field F] [NumberField F] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    {a a' B B' : ℝ} (h : a ≤ a') (h' : B ≤ B') : bound S a a B ≤ bound S a' a' B' := by
  have : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  unfold bound
  gcongr

theorem ExplicitSectionHeightBounds.exists (h : ExplicitSectionHeightBounds) {g : ℕ} (pos : 0 < g) (d : ℕ) (ε : ℝ) (hε : ε > 0) :
    ∃ B, CanonicalHeightWith2 g 0 d (1 + ε) (1 + ε) B := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, fun F E _ _ _ _ _ P C' p x' S deg gen card degree change hBound good m hm t s a s' a' h₁ h₂ h₃ h₄ =>
    ((h (n + g + d) g pos).1 (by omega) F E P C' p x' S (by omega) gen card degree change hBound good m hm t s a s' a'
      h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_left (upper_bound2 S ?_ le_rfl) (by positivity))⟩
  refine add_le_add_right (le_trans ?_ hn.le) _
  gcongr
  omega

theorem SmallModel2.hLocalNames {A : ℕ → ℕ} (h : SmallModel2 A) {g : ℕ} (two : 2 ≤ g) : UniformPlanePresentationBound g := fun d => by
  refine ⟨8 * g - 8, d * ∑ e ∈ Finset.range (d + 1), (A (g + e) : ℝ), fun F _ _ C S deg gen good => ?_⟩
  obtain ⟨z, G, top, hGSpec, zero, le, small⟩ := gen ▸ h F C S (gen ▸ two) good
  refine ⟨z, G, ⟨top, hGSpec.ne_zero, zero, le⟩, le_trans ?_ (upper_bound2 S (a := finrank ℚ F * A (g + finrank ℚ F))
    (B := finrank ℚ F * A (g + finrank ℚ F)) ?_ ?_)⟩
  · have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
    have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    simp only [StatementData.ht, ← Finset.sum_div, FrobeniusProjectiveFiltration.conductorSize2] at small
    rw [div_le_iff₀ (by positivity)] at small
    refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold bound
    ring
  all_goals
    gcongr
    exact Finset.single_le_sum (f := fun e => (A (g + e) : ℝ)) (fun _ _ => by positivity) (by simp; omega)

theorem higher_genus_bounds_of_small_models (w : FamilyHeightOfCanonicalAndPlaneBounds) (h : ExplicitSectionHeightBounds) {A : ℕ → ℕ} (s : SmallModel2 A) (g : ℕ) (two : 2 ≤ g) :
    UniformFamilyHeightBound g := w g (h.exists (by omega)) (s.hLocalNames two)

end ArithmeticCore.SmoothCurveData
