/- Reading edition
Combines a bounded log form presentation with a Vojta type bound to derive the uniform
model pair height conjecture.
-/

module
public import P.Arithmetic.S.SpecializationModelHeightReduction
public import P.Arithmetic.B.BoundedPresentationSelection

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

theorem uniform_pair_conjecture_of_vojta (hF : LogFormBoundedPresentation) (G : ℕ → ℕ) (h : ImportedPairHeightWith G) :
    UniformModelPairHeightConjecture := by
  intro P m k N f hlog ε hε
  obtain ⟨g₁, T, hb₁, hApproxSpec7⟩ := hF P m k N f hlog
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    exists_bounded_presentation P T m k f ⌈1 / ε⌉₊ g₁ hb₁ hApproxSpec7
  obtain ⟨U, hU⟩ := specialization_bound_of_height_bound P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | hBounded3
  · exact absurd hE hex
  · have hGEps : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hGEps
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
