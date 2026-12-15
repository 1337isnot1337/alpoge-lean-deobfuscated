/- Reading edition
Combines point and subgroup estimates with a chart representative of the identity to
establish a bound for the lifted growth function.
-/

module
public import P.Consequences.S.SubgroupTranslationInvariance
public import P.Consequences.G.GrowthBoundsForIntegralPointTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

open PolynomialQuotientMapStatement PointRelationConstruction IntegralApproximationReduction in
theorem lift_subgroup_bound_at_identity : PolynomialQuotientMapStatement := by
  intro G G' hBound hT hG hSLe hConst S g θ hA L _ _ _ _ δ pivot2 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, hFibreInterp, hMkEq, hZNondeg, hn, hUpperBound, hV, hStructure, hfh, hfe, hLinAll, hSchemeCrit, hinv⟩ :=
    exists_translation_invariant_point hBound.1 hT hG hSLe hConst S hA hδ hH he h0
  have hFifteenLe : G^[5] g + 15 ≤ G^[20] g := by
    have := hBound.1.add_le_iterate 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := three_mul_iterate_twenty_add_le hBound.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', hUpperBound.trans (iterate_le_lift_of_le_iterate hBound h5), hV.mono (iterate_le_lift_of_le_iterate hBound hbound), hStructure, hfe,
    fun p x hx hxo hpMem => ?_⟩
  have hZAux : Z.Specialises2 S.E p := by
    have : p ∈ S.specialisations Z := by rw [hZNondeg]; trivial
    exact this
  obtain ⟨J, hJ1, -, hJ⟩ := exists_specialisation_correspondence S hFibreInterp hMkEq hx hxo hZAux
  obtain ⟨p', hp', hpEval⟩ := hJ1 Φ f hLinAll o he.1 hpMem
  refine ⟨p', hp', ?_, fun s hs y hy hyo hyProp => ?_⟩
  · have hMem := pair_mem_of_closed hJ1 hFibreInterp hx he.1 hxo
    have := J.sub_mem hpEval (J.nsmul_mem hMem n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact mem_subgroup_of_dominated_specializes hH hSchemeCrit (hJ _ _ this)
  · obtain ⟨σ, hSigma, hSigmaInv⟩ := hinv s hs
    obtain ⟨w', hwMem, hwEq⟩ := exists_coords_translate_specialises S hFibreInterp hMkEq hx hxo hZAux s
    have hImage := map_has_coords_bind S hFibreInterp (σ : Ω →ₐ[S.E] Ω) (by rw [hSigma]; exact hwMem) hfh hLinAll
    rw [hSigmaInv] at hImage
    obtain ⟨v, hvUnit, hvy⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hy hwEq
    have hEvalBind : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_bind1_of_homogeneous hvy (hfh l)
    obtain ⟨q, hq, hqEval⟩ := hJ1 Φ _ hImage o he.1 (by rw [hEvalBind]; exact mul_ne_zero (pow_ne_zero _ hvUnit) hyProp)
    have h0q := J.sub_mem hqEval hpEval
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (eq_zero_of_zero_specialises S (hJ _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N hvUnit))
    have hScaled : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [hEvalBind, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hvUnit)]
    rw [← hqp, hScaled]
    exact hq'

end ArithmeticResults.LogCotangent2
