/- Reading edition
Combines minimal conjugates, coefficient descent, and count transfer to reduce uniform
preperiodic bounds to matched maps over fields of bounded degree.
-/

module
public import P.Arithmetic.D.DescentToGeneratedSubfield

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open Module

namespace ReductionStepsImplyUniform

theorem preperiodicCountAtMost_mono {F : Type} [Field F] {δ : ℕ} {f : HomogeneousMap2 F δ} {B B' : ℕ} (h : f.preperiodicCountAtMost B)
    (hB : B ≤ B') : f.preperiodicCountAtMost B' :=
  le_trans h (by exact_mod_cast hB)

theorem intermediateField_finrank_le {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end ReductionStepsImplyUniform

open ReductionStepsImplyUniform in
theorem reductions_imply_uniform : ReductionStepsImplyUniform := by
  intro hGaloisCompat hMin hExistsCoeff hResult hCount2 hMatchedGen H δ hδ d
  classical
  let boundFn : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup boundFn), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.preperiodicCountAtMost (2 * δ + 2)
  · exact preperiodicCountAtMost_mono hf (le_max_left _ _)
  have hf2 : ¬ f.preperiodicCountAtMost 2 := fun h => hf (preperiodicCountAtMost_mono h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← hGaloisCompat F δ f g M _ hfg]
  have hg2 : ¬ g.preperiodicCountAtMost (2 * δ + 2) := fun h => hf ((hGaloisCompat F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.isPreperiodic ![t, 1]}
  have hsub : ∀ t : F, g.isPreperiodic ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, hCoeff⟩ := hExistsCoeff F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := hResult F E δ g c hc hCoeff
  have hnorm : h.MatchedGenerated := hMatchedGen F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have hFinrankLe : finrank ℚ E ≤ d := hF ▸ intermediateField_finrank_le E
  have hCountBound : h.preperiodicCountAtMost (boundFn (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine preperiodicCountAtMost_mono (hCount2 F E δ g h c hc hh hsub _ hCountBound) ?_
  exact le_trans (Finset.le_sup (f := boundFn) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end ArithmeticCore.UniformDegreeBound2
