/- Reading edition
Combines normalization and point-count hypotheses to extend a restricted bound by summing
over field degrees up to d and adding 2δ + 3.
-/

module
public import P.Arithmetic.E.ExplicitBoundReductionStatements
public import P.Arithmetic.U.UniformCountingViaMatchedDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open ArithmeticCore.UniformDegreeBound2 ArithmeticCore.UniformDegreeBound2.ReductionStepsImplyUniform Module

namespace UniformPointBoundReduction

theorem two_mul_degree_add_two_le_transform (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ cumulativePreperiodicBound B δ d := by
  unfold cumulativePreperiodicBound
  omega

theorem bound_le_transform_of_degree_le (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ cumulativePreperiodicBound B δ d := by
  unfold cumulativePreperiodicBound
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end UniformPointBoundReduction

open UniformPointBoundReduction in
theorem uniform_bound_of_restricted_bound : UniformPointBoundReduction := by
  intro hGaloisCompat hMin hExistsCoeff3 hResult2 hCount4 hMatchedGen B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.preperiodicCountAtMost (2 * δ + 2)
  · exact preperiodicCountAtMost_mono hf (two_mul_degree_add_two_le_transform B δ d)
  have hf2 : ¬ f.preperiodicCountAtMost 2 := fun h => hf (preperiodicCountAtMost_mono h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← hGaloisCompat F δ f g M _ hfg]
  have hg2 : ¬ g.preperiodicCountAtMost (2 * δ + 2) := fun h => hf ((hGaloisCompat F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.isPreperiodic ![t, 1]}
  have hsub : ∀ t : F, g.isPreperiodic ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, hcBound⟩ := hExistsCoeff3 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := hResult2 F E δ g c hc hcBound
  have hnorm : h.MatchedGenerated := hMatchedGen F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have hFinrankPos : finrank ℚ E ≤ d := hF ▸ intermediateField_finrank_le E
  have hCount : h.preperiodicCountAtMost (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact preperiodicCountAtMost_mono (hCount4 F E δ g h c hc hh hsub _ hCount) (bound_le_transform_of_degree_le B hFinrankPos)

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
