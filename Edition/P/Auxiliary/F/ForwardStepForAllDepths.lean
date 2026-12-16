/- Reading edition
Proves the forward step on the full set by orthogonal shifts at infinite depth. Combines
both cases for admissible places of positive depth, positive R.n and separated log widths.
-/

module

public import P.Auxiliary.F.FiniteDepthShearInvariance
import P.Auxiliary.O.OrthogonalCopiesAndIntermediateScales

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
theorem forwardStep_inf (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.inf u).IsAdmissiblePlace R) {w w' : ℕ → ℝ}
    (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hAlphaNeGamma hBoxLaw hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [Place2.multiplier, one_smul]
  refine dist_le_zero.1 (W.toHeightModel.dist_map_le_of_orthogonal_shifts h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := GrowthScale.exists_independent_box_extension hBoxLaw.1 fun k : Fin m × Fin 2 =>
      Interlacing.intermediate_pair_scale_admissible hw hw' h2 k.2
  have hExtBoxLaw : R.JointBoxLaw (Sum.elim Z C) _ := hC (fun β _ v => v β) z hBoxLaw
  have hUpdatedBoxLaw := Interlacing.box_family_update_add_coord hExtBoxLaw (Sum.inl_injective.ne hAlphaNeGamma) (by
    filter_upwards [h2, Interlacing.eventually_log_J_nonneg] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have extData := HeightModel.BoxLawsWithUniformResidues.of_joint_box_law hExtBoxLaw
  have updatedData := HeightModel.BoxLawsWithUniformResidues.of_joint_box_law hUpdatedBoxLaw
  have clean := @W.defectFreeFamilies_univ_of_depth_pos R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, Interlacing.ext m x, Interlacing.ext m x, Interlacing.copyWeights σ y,
      Interlacing.copyWeights σ y, updatedData, extData,
    clean _ _ hUpdatedBoxLaw fun _ => trivial, clean _ _ hExtBoxLaw fun _ => trivial, ?_, Interlacing.K_ext_eq_restrict _ extData x,
    Interlacing.K_copyWeights_update_inl _ extData updatedData y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [Interlacing.K_ext_eq_restrict _ updatedData, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [GramCone.norm_sq_eq_gram_self, Interlacing.gram_K_copyWeights _ updatedData, ite_eq_left rfl]
  · exact (Interlacing.gram_K_copyWeights _ updatedData y l l').trans (ite_eq_right e)
  · refine Interlacing.nu_K_update_add_via_pair W hn h (Interlacing.separation_of_intermediate_pair hAlphaNeGamma
      h1 h2 l) hExtBoxLaw ?_ (fun j => ?_) fun j => ?_
    · simpa [Interlacing.ext, Interlacing.copyWeights, y] using hx
    · simp [Interlacing.ext, Interlacing.copyWeights, y]
    · simp [Interlacing.ext, Interlacing.copyWeights, y]
theorem forwardStep_of_isAdmissiblePlace (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.AdmissibleLogWidth w)
    (hw' : R.AdmissibleLogWidth w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.forwardStep_fin hn h hd hw hw' h1 h2
  | inf u => exact W.forwardStep_inf hn h hw hw' h1 h2
end HeightEstimateModel

end AuxiliaryTheory.GrowthScaleModels
