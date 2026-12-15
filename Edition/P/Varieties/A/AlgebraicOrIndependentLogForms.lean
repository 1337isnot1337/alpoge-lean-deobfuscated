/- Reading edition
Combines form laws, invariance, good models, smooth reduction, alternating-form ideals,
canonical classes and uniform frames to show that for positive parameters, traced matrix
height conditions force logarithmic forms to be algebraic or independent.
-/

import P.Varieties.A.AlgebraicOrLogFormsAlternative
import P.Hypersurfaces.F.FiniteValuationChartCriterion

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial

theorem quantitative_companion_of_frames : FormLaws → NiceFormInvariance → GoodModelLaws → ModelGivesSmoothReduction → IdealFromAlternatingForm → SmoothCanonicalClassExists → UniformFrameExistence → SmoothHypersurfaces2.weightedSimplex →
    ∀ a b, 0 < a → ExistsInvariantFormMetric a b → AlgebraicOrIndependentLogForms a b := by
  intro hBoundedSlope hGlConjReindex fl fg castIntegralMatrix co fb hMulEqZero a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ weightedMonomial ln hGraphSubgroup
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases castIntegralMatrix N n d a b K I a0 weightedMonomial ln with rfl | ⟨t, -, F, interp, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : hom_isSaturated (⊥ : Ideal (Poly2 N K)) = ⊥ := le_bot_iff.1 fun f h => (weightedMonomial.cut f).2 ((hBoundedSlope.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (hBoundedSlope.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(hBoundedSlope.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, hThetaSpec, tr⟩ := hm N n d (multiDegreeIndex t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have hInterpProp := ((hGlConjReindex t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 interp
  have key := SmoothHypersurfaces2.ValuationRatioCharts.exists_chart_subset_iff e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 hThetaSpec k K F _ ((hC K F).2 interp) (SmoothHypersurfaces2.ValuationRatioCharts.finite_ratio_charts e x fun l => aeval x (g l))
    fun T hT O hO hOMemT => by
      obtain ⟨g₁, m₁⟩ := hGraphSubgroup O hO ((key O).1 ⟨T, hT, hOMemT⟩)
      obtain ⟨r₁, i₁⟩ := ((hGlConjReindex t N n d a b K F).1 interp).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.isMultihomogeneous_action).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((hGlConjReindex t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (SmoothHypersurfaces2.ValuationRatioCharts.one_le_valuation_div_iff O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos interp.pos)
      have hRhoNeZero : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos interp.pos).ne'])
      refine ⟨_, Units.mk0 ρ hRhoNeZero • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((hBoundedSlope.linearSubst4 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((hBoundedSlope.linearSubst4 t N _ _).2.2.2.1 d hInterpProp.isMultihomogeneous_action).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (hBoundedSlope.components3 t N d).1
    refine Or.inl ⟨h, Set.range (components3 d (linearSubst4 h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact SmoothHypersurfaces2.ValuationRatioCharts.isAlgebraic_of_adjoin_empty_family _ _ (h3 _)
    · have e₁ : components3 d (map (algebraMap K (AlgebraicClosure K)) F) = quarterMin (algebraMap K _) (components3 d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, quarterMin, coeff_map, coeff_map, hj]
      have e₂ : (defectIdeal d F).map (map (algebraMap K (AlgebraicClosure K))) = defectIdeal d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [defectIdeal, defectIdeal, e₁, ((hBoundedSlope.gen N K _ (components3 d F)).2.2.2 _ _).1, (hBoundedSlope.field N K _ _).2.1]
      rw [e₂, ← (((hGlConjReindex t N n d a b _ _).1 hInterpProp).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * SmoothHypersurfaces2.one2 τ i, hp, (hMulEqZero k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, hRhoFamily⟩ := h4 O hO
  obtain ⟨t, c, z, h7, hAuxBound, hGrowth⟩ := (hMulEqZero k K p m τ (f * SmoothHypersurfaces2.one2 τ i)).2 O _ ρ hO h5 (hRhoFamily i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(hAuxBound a e i).1, fun hb => (hAuxBound a e i).2 ((key O).2 hb)⟩, hGrowth⟩

end ProjectiveVarieties2
