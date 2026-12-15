/- Reading edition
Combines the curve model and differential spanning hypotheses with linear independence of
1/y and t/y to establish genus at least two for squarefree sextics.
-/

module
public import P.Consequences.S.SexticCurveGenusReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.Curves2

private theorem linear_independent_mul_transcendental {k K : Type} [Field k] [Field K] [Algebra k K] {t s : K}
    (ht : Transcendental k t) (hs : s ≠ 0) : LinearIndependent k ![s, t * s] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have hp : aeval t (C a + C b * X) = 0 := by
    have : (algebraMap k K a + algebraMap k K b * t) * s = 0 := by
      simp only [Algebra.smul_def] at h
      linear_combination h
    simpa [hs] using this
  have h0 : C a + C b * X = 0 := by
    by_contra hNonzero
    exact ht ⟨_, hNonzero, hp⟩
  exact ⟨by simpa using congr_arg (coeff · 0) h0, by simpa using congr_arg (coeff · 1) h0⟩

theorem sextic_genus_of_regular_differentials : SexticGenusReduction := by
  intro hReductionBound hSpan hconst hForms k K _ _ _ _ f t y hf hHomogMonic minConjHeight
  have hConst : IsCurveFunctionField k K := hconst k K f t y hf (by omega) minConjHeight
  have hy2 : y ^ 2 = aeval t f := by
    have := minConjHeight.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hy : y ≠ 0 := by
    rintro rfl
    have hfNe : f ≠ 0 := by
      rintro rfl
      simp at hHomogMonic
    exact minConjHeight.transcendental ⟨f, hfNe, by rw [← hy2]; ring⟩
  obtain ⟨hr₁, hr₂⟩ := hForms k K f t y hf hHomogMonic hy2 hy
  obtain ⟨𝓑, rfl, -⟩ := hReductionBound k K hConst t minConjHeight.transcendental
  obtain ⟨-, hsub, -, -, hbij⟩ := hSpan k K 𝓑
  let L : K →ₗ[k] Ω[K⁄k] :=
    (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : regularDifferentials k K ≤ (Submodule.span k (Set.range 𝓑.s)).map L := by
    intro ω hω
    obtain ⟨s, rfl⟩ := hbij.2 ω
    exact ⟨s, hsub s hω, rfl⟩
  have := FiniteDimensional.span_of_finite k (Set.finite_range 𝓑.s)
  have : FiniteDimensional k (regularDifferentials k K) := Submodule.finiteDimensional_of_le hle
  let v : Fin 2 → regularDifferentials k K := ![⟨_, hr₁⟩, ⟨_, hr₂⟩]
  have hLinIndep : LinearIndependent k v := by
    refine LinearIndependent.of_comp (regularDifferentials k K).subtype ?_
    convert (linear_independent_mul_transcendental minConjHeight.transcendental (inv_ne_zero hy)).map' L
      (LinearMap.ker_eq_bot.2 hbij.1) using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨hConst, by simpa [genus2] using hLinIndep.fintype_card_le_finrank⟩

end ArithmeticResults.HyperellipticHeights
