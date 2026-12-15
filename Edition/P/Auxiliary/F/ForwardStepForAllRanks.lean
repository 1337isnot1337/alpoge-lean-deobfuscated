/- Reading edition
Establishes the forward step property for infinite rank distances and for any admissible
rank distance with positive depth, under logarithmic separation conditions between the two
admissible log widths.
-/

module
public import P.Auxiliary.F.ForwardStepShearInvariance
import P.Auxiliary.C.CopyFiltrationExtensions

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
theorem forwardStep_inf (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.inf u).withinBounds R) {w w' : ℕ → ℝ}
    (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ a hPowNeZero hFibreInterp hZPow hGammaEq _ hI
  subst hZPow hGammaEq
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : IntegerSequence) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (HeightModel.dist_map_le_of_orthogonal_shifts W.toHeightModel h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := GrowthScale.exists_independent_box_extension (τ := Fin m × Fin 2) hFibreInterp.1
    (w := fun k => BoxFamilyLemmas.intermediatePairScales R (z γ) k.2) fun k => BoxFamilyLemmas.intermediate_pair_scale_admissible hw hw' h2 k.2
  have hV : R.JointBoxLaw (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z hFibreInterp
  have hV' := BoxFamilyLemmas.box_family_update_add_coord hV (Sum.inl_injective.ne hPowNeZero) (by
    filter_upwards [h2, h.1, BoxFamilyLemmas.eventually_log_J_nonneg] with i hi hu hIndexJ
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (Place2.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := HeightModel.StructuralData.of_joint_box_law hV
  have hF' := HeightModel.StructuralData.of_joint_box_law hV'
  refine ⟨_, inferInstance, _, _, BoxFamilyLemmas.ext m a, BoxFamilyLemmas.ext m a, BoxFamilyLemmas.copyFiltration σ y,
    BoxFamilyLemmas.copyFiltration σ y, hF', hF, flat_univ_of_depth_pos W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    flat_univ_of_depth_pos W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        BoxFamilyLemmas.K_ext_eq_restrict W.toHeightModel hF a,
    fun l => BoxFamilyLemmas.K_copy_filtration_update_inl W.toHeightModel hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [BoxFamilyLemmas.K_ext_eq_restrict W.toHeightModel hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [GramCone.norm_sq_eq_weighted_step_sum, BoxFamilyLemmas.gram_K_copy_filtration W.toHeightModel hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (BoxFamilyLemmas.gram_K_copy_filtration W.toHeightModel hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [BoxFamilyLemmas.nu_K_update_add_via_pair W hn h (BoxFamilyLemmas.log_width_separation_insert_pair hPowNeZero h1 h2 l) hV
      (by simpa [y, BoxFamilyLemmas.ext, BoxFamilyLemmas.copyFiltration] using hI) (fun j => by simp [y, BoxFamilyLemmas.ext,
          BoxFamilyLemmas.copyFiltration])
      fun j => by simp [y, BoxFamilyLemmas.ext, BoxFamilyLemmas.copyFiltration]]
    exact (dist_self _).le
theorem forwardStep_of_withinBounds (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.AdmissibleLogWidth w)
    (hw' : R.AdmissibleLogWidth w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.forwardStep_fin hn h hd hw hw' h1 h2
  | inf u => exact W.forwardStep_inf hn h hw hw' h1 h2
end HeightEstimateModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
