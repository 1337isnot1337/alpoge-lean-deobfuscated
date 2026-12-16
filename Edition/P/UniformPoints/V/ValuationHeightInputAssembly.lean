/- Reading edition
Combines four hypotheses, including a valuation coordinate condition, to establish a
further result in the valuation height framework.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.UniformPoints.U.UniformValuationDenominator

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationHeights
open MvPolynomial Set
open UniformBounds2 (inWidth HasLogJacobianValuationBound mem_weightedDerivationSpace_iff)

theorem perm_apply_eq_of_fixes_torsion (height_base_change_of_jacobian_bounds : UniformPoints2.localChartsCoverPlaces) (hUniform18 : UniformPoints2.chartWronskianProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) : UniformPoints2.integralFunctionsAlgebraic := by
  intro s k K _ _ _ _ fg σ _ _ z D coordForm ac ne M _ x l u x1 top scaleChain _ hAux _ j f hf
  obtain ⟨co, hCo⟩ := height_base_change_of_jacobian_bounds k K fg σ z D coordForm (Fin M) x top ac x1 scaleChain
  have lv := derivation_space_properties_proof k K fg σ z D coordForm
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => Invariant2.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)⟩
  have scaleChain : ∀ O m t γ, HasLogJacobianValuationBound D O m t γ → O.valuation f * γ ≤ 1 → HasLogJacobianValuationBound D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ inWidth D l := mem_weightedDerivationSpace_iff.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := hAux.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ inWidth D (l * n) := fun n => by
    induction n with
    | zero => exact mem_weightedDerivationSpace_iff.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (inWidth D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ hAux.2.1 h1
  refine hCo _ _ fun O b pd => ?_
  obtain ⟨w, i, hCoordWeight, -⟩ := pd.2.2
  obtain ⟨dimGain, -, ⟨π, hπ⟩, -⟩ := dvr_of_transcendence_center k K fg σ O w i hCoordWeight
  rcases hf O b π pd hπ with g | g
  · obtain ⟨J, hJ⟩ := co O b pd
    have h1 := (hUniform18 k K fg σ z D coordForm O _ dimGain.2 hJ).2.2 π hπ _ (p0 (b, J))
    obtain ⟨hValLe, D', hGood, -⟩ := hJ
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) hGood.tb O dimGain.2 hValLe)
    rw [map_mul, mul_comm] at h2
    exact scaleChain O _ t _ (g e t ht)
      ((mul_le_mul_right ((pow_le_pow_right_of_le_one' hπ.2.1.le (he (b, J))).trans h1) _).trans h2)
  · exact scaleChain O _ t _ (mem_weightedDerivationSpace_iff.1 ht O dimGain) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end UniformPoints2.ValuationHeights
