/- Reading edition
Verifies scale-separation conditions and uses an auxiliary third index with triple-form
updates to prove projections are invariant under shears, establishing the forward step for
finite depth data.
-/

module

public import P.Auxiliary.H.HeightLowerBoundsAndFlatness
import P.Auxiliary.V.ValuationInvarianceUnderTransvections

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open HeightModel

private theorem scale_conditions_aux {R : GrowthScale} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.AdmissibleLogWidth (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.AdmissibleLogWidth (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hEventuallyGeOne := (GrowthScale.tendsto_scale_atTop (R := R)).eventually_ge_atTop 1
  have hLogNonneg12 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hEventuallyGeOne.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨PairSplit.admissible_of_sandwich hw hw' ?_, PairSplit.admissible_of_sandwich hw hw' ?_, ?_, ?_⟩
  · filter_upwards [hLogNonneg12, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hLogNonneg12, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hEventuallyGeOne, hLogNonneg12, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hEventuallyGeOne, hu, hLogNonneg12, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
theorem proj_update_tripleForm (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z) {α γ : σ} (hNonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.AdmissibleLogWidth fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := PairSplit.pair_hypotheses_of_gap hDataZ hNonzero h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact PairSplit.valuation_fin_transvect W hn h hDataZ hNonzero hP hw
  | inf u => exact PairSplit.valuation_inf_transvect W hn h hDataZ hNonzero hP hw

private theorem proj_shear_fin_aux (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → IntegerProcess} {v} (hV : R.JointBoxLaw V v) {α γ ξ : σ} (alpha_ne_gamma : α ≠ γ) (hAlphaNeXi : α ≠ ξ)
    (hXiNeGamma : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (target_matches : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + constantLift u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hAlphaRel, hNegRel, hLiftRel⟩ := scale_conditions_aux (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogShift : R.AdmissibleLogWidth fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : InterlacingTails (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [target_matches] using hw
  have levels : ∀ l, level2 (fun j => w (α, j)) l ≤ level2 (fun j => w (ξ, j)) l := fun l => by simp only [target_matches, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := by simp
  have hNegTransform := PairSplit.nondeg_transvect hV hAlphaNeXi (χ := -1) (by simpa [hξ] using hNegRel)
  have hLiftTransform := PairSplit.nondeg_transvect hV alpha_ne_gamma (χ := constantLift u) (by simpa using hLiftRel)
  set V₁ := Function.update V α (V α + (-1 : IntegerSequence) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + constantLift u • V γ) with hV₂
  have size₁ : R.BoxLaw ((1 : IntegerSequence) • V α + (-1 : IntegerSequence) • V ξ) (v α) := by simpa [hV₁] using hNegTransform.coordinate2 α
  have size₂ : R.BoxLaw (V α + constantLift u • V γ) (v α) := by simpa [hV₂] using hLiftTransform.coordinate2 α
  have weightedColumnBlocks := (StructuralData.of_joint_box_law hNegTransform).shearMatrix hXiNeGamma (β := 1) (χ := constantLift u) (GrowthScale.exponential_bound_const 1) one
    ⟨_, by simpa using (PairSplit.pair_hypotheses_of_gap (u := u) hNegTransform hXiNeGamma h.1 hd hx hLogShift).box_law_add_smul_right ()⟩
  rw [one_smul] at weightedColumnBlocks
  set V₃ := Function.update V₁ ξ (V₁ ξ + constantLift u • V₁ γ) with hV₃
  have sum : (1 : IntegerSequence) • V₃ α + (1 : IntegerSequence) • V₃ ξ = V α + constantLift u • V γ := by
    simp [hV₃, hV₁, hAlphaNeXi, hAlphaNeXi.symm, alpha_ne_gamma.symm]
  have last : Function.update V₃ α (V α + constantLift u • V γ) = Function.update V₂ ξ (V₂ ξ + constantLift u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hAlphaNeXi.symm, alpha_ne_gamma.symm, Function.update_comm hAlphaNeXi]
  have hNegStep := W.combination_update_elementary V α ξ 1 (-1) w hAlphaNeXi (StructuralData.of_joint_box_law hV).1 hV.prime_power_equidistribution (GrowthScale.exponential_bound_const 1)
    (GrowthScale.exponential_bound_const (-1)) one ⟨_, size₁⟩ levels
  have hPosStep := W.combination_update_elementary V₃ α ξ 1 1 w hAlphaNeXi weightedColumnBlocks.1 weightedColumnBlocks.2 (GrowthScale.exponential_bound_const 1) (GrowthScale.exponential_bound_const 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hNegStep
  rw [sum, last] at hPosStep
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + constantLift u • V₂ γ)) w) :=
        (W.proj_update_tripleForm hn h hd hLiftTransform hXiNeGamma hx hLogShift w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hPosStep]
    _ = W.ν _ (W.K V₁ w) := W.proj_update_tripleForm hn h hd hNegTransform hXiNeGamma hx hLogShift w hw'
    _ = W.ν _ (W.K V w) := by rw [hNegStep]

theorem forwardStep_fin (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNonzero hDataZ hα hγ _ hy
  subst hα hγ
  obtain ⟨xScale, -, -, hLiftRel⟩ := scale_conditions_aux (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toHeightModel.dist_map_le_of_orthogonal_shifts h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := GrowthScale.exists_independent_box_extension hDataZ.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => xScale
  have hProjectionSpec := hX (fun δ _ x => x δ) z hDataZ
  have hInlSpec := PairSplit.nondeg_transvect hProjectionSpec (α := .inl α) (γ := .inl γ) (by simpa) (χ := constantLift u) (by simpa using hLiftRel)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + constantLift u • V (.inl γ)) with hV'
  have weightedColumnBlocks := StructuralData.of_joint_box_law hProjectionSpec
  have hInlConsequence := StructuralData.of_joint_box_law hInlSpec
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hZeroOutsideInl : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + constantLift u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, hInlConsequence, weightedColumnBlocks, W.flat_univ_of_depth_pos hn h hd _ _ hInlSpec fun _ => trivial,
    W.flat_univ_of_depth_pos hn h hd _ _ hProjectionSpec fun _ => trivial, ?_, W.combination_comp_embedding V _ A weightedColumnBlocks.1 weightedColumnBlocks.2 hZeroOutsideInl, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.combination_comp_embedding V' _ A hInlConsequence.1 hInlConsequence.2 hZeroOutsideInl, restrict]
    rfl
  · rw [W.toHeightModel.combination_single_block hInlConsequence (.inr l) fun j => y (α, j), W.toHeightModel.combination_single_block weightedColumnBlocks (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toHeightModel.combination_single_block hInlConsequence (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [GramCone.norm_sq_eq_weighted_step_sum, W.toHeightModel.gram_combination_eq_sum (StructuralData.of_joint_box_law (hInlSpec.coordinate2 (.inr l))), Fintype.sum_unique]
  · refine (W.toHeightModel.gram_combination_eq_sum hInlConsequence _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (proj_shear_fin_aux W hn h hd hProjectionSpec (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end HeightEstimateModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
