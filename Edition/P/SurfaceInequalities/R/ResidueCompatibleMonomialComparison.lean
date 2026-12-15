/- Reading edition
Shows that residue-compatible data make a monomial divisor plus a closure term comparable
to a congruence-type divisor. Assembles this into a comparison theorem for monomial
heights.
-/

import P.SurfaceInequalities.S.SpanNormLatticeRestriction
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem monomial_divisor_comparable {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : MonomialOrd σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → RationalDivisor K} {E : RationalDivisor K} {H : σ → Finset (σ →₀ F)} (h : LeadingTermFamily L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    MutuallyComparable L Ω (mono M α + (finsetDivisor K S₀ + (m : ℚ) • E)) (level2 K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← mono_add_const, level2, divisorValue_add, divisorValue_add, divisorValue_mono, divisorValue_mono]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem monomial_height_comparison : TopVolumeReduction := by
  intro _ hG hTranslate hProductBound hLocalRefinement hSetAux L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := hSetAux L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := hTranslate L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨hBig, hgr⟩ := h (finsetDivisor K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 hPhiSection using hProductBound L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := span_restriction_and_exposed hG ht hBig (I.biUnion fun α => (productSet2 S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := weightedOrder3 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.of_mutually_comparable (monomial_divisor_comparable hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨hBoundedPreds, hFormula⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨hSaturated, hLift⟩ := (k α).2 _ hBoundedPreds fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := hPhiSection α α.2 s hs
    rw [this] at hSaturated hLift
    exact ⟨hSaturated, fun b => (hLift b).trans (hFormula b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (monomial_divisor_comparable hH S₀ (hI α α.2).1).toMvPolynomial3.fiberEulerCharacteristic hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (monomial_divisor_comparable hH S₀ (hI α α.2).1).toMvPolynomial3
    have := (key α).2
    rw [s.scaledIntersection hB s, ← (hI α α.2).1]
    push_cast
    exact this

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
