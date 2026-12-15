/- Reading edition
Combines a bounded log form presentation with a growth hypothesis to derive the sharp
discriminant pair height bound via models and bounded presentations.
-/

module
public import P.Arithmetic.S.SpecializationModelHeightReduction
public import P.Arithmetic.B.BoundedPresentationSelection

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

theorem sharp_pair_bound_of_log_forms (hF : LogFormBoundedPresentation) (G : ℕ → ℕ) (h : chartBoundsStatement G) :
    SharpDiscriminantPairHeightBound := by
  intro P m k N f hlog d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f hlog
  obtain ⟨g, q, p, hg, hbg, hgBound4, hp, hq, hqp⟩ :=
    exists_bounded_presentation P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := specialization_bound_of_height_bound P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have hGEps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y hDiff hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg hgBound4 hp hqp F y hy with hex' | hle
  · rw [hDiff] at hex'
    exact absurd hex' hex
  · rw [hDiff] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
