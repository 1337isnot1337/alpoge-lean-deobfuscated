/- Reading edition
Proves that summing indicator functions over the disjointed sets of a countable union
recovers the function, and uses Borel measurability with a countable cover to establish a
bundled implication for finite covers.
-/

import P.GeometricBounds.C.ComplexJacobianAndLocalMassTransfer
import P.GeometricBounds.C.CountableLocalizationOfCoverMass

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace DisjointCoverMeasure

private theorem tsum_disjointed_indicator_eq {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end DisjointCoverMeasure

open DisjointCoverMeasure in
theorem cover_measure_decomp_proof : JacobianMassFromCoordinateTransfer := by
  intro sh hAux _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, hNMeas, hNDisj, hN⟩ := exists_countable_open_section_cover sh hAux hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (hNMeas k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := omega_subset_of_scaled_auto h
  have hDisjSub : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have hJCont : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hJCont.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have hDisjointedIndicator : ∀ k, V.mass2 ((disjointed N k).indicator g) =
      U.mass2 ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := mass_change_of_variables_on_section h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (mass_congr fun x hx => ?_).trans (key.trans (mass_congr fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.mass2 g = V.mass2 fun x => ∑' k, (disjointed N k).indicator g x :=
        mass_congr fun x hx => (tsum_disjointed_indicator_eq g (hNDisj hx)).symm
    _ = ∑' k, V.mass2 ((disjointed N k).indicator g) :=
        mass_tsum hAux h.1 fun k => measurable_restrict_indicator (hA k) (hg.mono inter_subset_right)
    _ = U.mass2 fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr hDisjointedIndicator,
          mass_tsum hAux hU.1 fun k => measurable_restrict_indicator (hA k) (hF.mono (hDisjSub k))]
    _ = _ := mass_congr_off_null_image (volume_image_autoDomain_compl_null sh hU h) fun x hx =>
        tsum_disjointed_indicator_eq _ (hNDisj (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end ArithmeticCore.MilnorWood2.ChartCover2
