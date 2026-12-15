/- Reading edition
Proves that shearing a component by a rank-depth multiple of a much smaller component
leaves projections unchanged, yielding the forward step property for finite rank distances
with positive depth.
-/

module
public import P.Auxiliary.H.HeightEstimateLowerBounds
import P.Auxiliary.S.ShearInvarianceForAdmissiblePathPairs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open HeightModel

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
theorem proj_update_tripleForm (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z) {α γ : σ} (hNonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.AdmissibleLogWidth fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := DepthStep2.pair_hypotheses_of_gap hDataZ hNonzero h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact DepthStep2.valuation_fin_transvect W hn h hDataZ hNonzero hP hw
  | inf u => exact DepthStep2.valuation_inf_transvect W hn h hDataZ hNonzero hP hw

private theorem admissible_shifts_and_exp_bounds {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.AdmissibleLogWidth w) (hy : R.AdmissibleLogWidth y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.AdmissibleLogWidth (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.AdmissibleLogWidth (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨DepthStep2.admissible_of_sandwich hw hy ?_, DepthStep2.admissible_of_sandwich hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨hJNonneg, hl, _, hl', h⟩
    rw [← Real.exp_log hJNonneg, ← Real.exp_add, Real.exp_log hJNonneg]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨hJNonneg, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hJNonneg, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem one_isBoundedExpGrowth : R.ExpBounded (1 : IntegerSequence) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem finite_place_invariant_under_add_multiple (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R)
    (hd : 0 < (Place2.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → IntegerProcess}
    {v : ι → ℕ → ℝ} (hV : R.JointBoxLaw V v) {α γ ξ : ι} (hαγ : α ≠ γ) (hAlphaXi : α ≠ ξ) (hShearNe : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : InterlacingTails (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + constantLift u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, hThird, hScaleCond2⟩ := admissible_shifts_and_exp_bounds (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have hGrowth : R.AdmissibleLogWidth fun i => v ξ i + Real.log (u i) :=
    DepthStep2.admissible_of_sandwich (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1, h.1] with i hXi13 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have hEventually : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((Place2.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have hRelY : InterlacingTails (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have hOrderLe : ∀ l, level2 (fun j => y (α, j)) l ≤ level2 (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have hNonzero : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + constantLift u • V γ) with hVTwoDef
  set V₁ := Function.update V α (V α + (-1 : IntegerSequence) • V ξ) with hVOneDef
  have hV₂ : R.JointBoxLaw V₂ v :=
    DepthStep2.nondeg_transvect hV hαγ (by filter_upwards [hScaleCond2] with i hi; simpa [constantLift] using hi)
  have hV₁ : R.JointBoxLaw V₁ v :=
    DepthStep2.nondeg_transvect hV hAlphaXi (by filter_upwards [hThird, hξ] with i hi hXi13; simpa [hXi13] using hi)
  have hVTwoXi : V₂ ξ = V ξ := Function.update_of_ne hAlphaXi.symm _ _
  have hVTwoGamma : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have hVOneXi : V₁ ξ = V ξ := Function.update_of_ne hAlphaXi.symm _ _
  have hVOneGamma : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have hV2Bound := proj_update_tripleForm W hn h hd hV₂ hShearNe hEventually hGrowth y hRelY
  have hV1Bound := proj_update_tripleForm W hn h hd hV₁ hShearNe hEventually hGrowth y hRelY
  set V₃ := Function.update V₁ ξ ((Place2.fin u).tripleForm (V₁ ξ) (V₁ γ)) with hVThreeDef
  have hGraded : StructuralData R V₃ := by
    have hs : R.BoxLaw (V₁ ξ + constantLift u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      GrowthScale.AdmissiblePathPair.box_law_add_smul_right (DepthStep2.pair_hypotheses_of_gap hV₁ hShearNe h.1 hd hEventually hGrowth) ()
    have := StructuralData.shearMatrix (StructuralData.of_joint_box_law hV₁) hShearNe one_isBoundedExpGrowth hNonzero ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : IntegerSequence) • V ξ) + (V ξ + constantLift u • V γ) = V α + constantLift u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have hVThreeSum : V₃ α + V₃ ξ = V₂ α := by
    rw [hVThreeDef, Function.update_self, Function.update_of_ne hAlphaXi, hVOneXi, hVOneGamma, hVOneDef, Function.update_self,
      hVTwoDef, Function.update_self]
    exact hsum
  have E2 := W.toHeightModel.combination_update_elementary V₃ α ξ 1 1 y hAlphaXi hGraded.1 hGraded.2 one_isBoundedExpGrowth one_isBoundedExpGrowth hNonzero
    ⟨v α, by rw [one_smul, one_smul, hVThreeSum]; exact hV₂.coordinate2 α⟩ hOrderLe
  have key : Function.update V₃ α ((1 : IntegerSequence) • V₃ α + (1 : IntegerSequence) • V₃ ξ) =
      Function.update V₂ ξ ((Place2.fin u).tripleForm (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, hVThreeSum, hVTwoXi, hVTwoGamma]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne hAlphaXi]
    · by_cases hBetaXi : β = ξ
      · subst hBetaXi; simp [V₃, hVOneXi, hVOneGamma, Function.update_of_ne hAlphaXi.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne hBetaXi, Function.update_of_ne hβα]
  have hKEq : W.K V₁ y = W.K V y := by
    have := W.toHeightModel.combination_update_elementary V α ξ 1 (-1) y hAlphaXi (StructuralData.of_joint_box_law hV).1 (StructuralData.of_joint_box_law hV).2
      one_isBoundedExpGrowth ⟨0, Eventually.of_forall fun i => by simp⟩ hNonzero
      ⟨v α, by have := hV₁.coordinate2 α; rwa [hVOneDef, Function.update_self, ← one_smul IntegerSequence (V α)] at this⟩ hOrderLe
    rwa [one_smul] at this
  rw [← hV2Bound, ← key, E2, hV1Bound, hKEq]

theorem forwardStep_fin (hn : 0 < R.n) {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toHeightModel.ForwardStep (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, hScaleCond2⟩ := admissible_shifts_and_exp_bounds (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y hNonzero hDataZ hAlphaEq hGammaEq _ hI
  subst hAlphaEq hGammaEq
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + constantLift u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (HeightModel.dist_map_le_of_orthogonal_shifts W.toHeightModel h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hXSpec⟩ := GrowthScale.exists_independent_box_extension (τ := Fin m) hDataZ.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := hXSpec (fun β _ v => v β) z hDataZ
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => hNonzero (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + constantLift u • Sum.elim Z X (Sum.inl γ)) with hComp29
  have hV' : R.JointBoxLaw V' _ :=
    DepthStep2.nondeg_transvect hV hαγ (by filter_upwards [hScaleCond2] with i hi; simpa [constantLift] using hi)
  have hF := StructuralData.of_joint_box_law hV
  have hF' := StructuralData.of_joint_box_law hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with hBDef
  have hA : ∀ {Y : σ ⊕ Fin m → IntegerProcess}, StructuralData R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.toHeightModel.combination_comp_embedding _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have hVInl : V' ∘ Sum.inl = Function.update Z α (Z α + constantLift u • Z γ) := by
    funext β
    rw [hComp29, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', pairing2 (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [HeightModel.gram_combination_eq_sum W.toHeightModel hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    flat_univ_of_depth_pos W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    flat_univ_of_depth_pos W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', hVInl], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine HeightModel.combination_congr_on_support W.toHeightModel hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, hComp29, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← GramCone.norm_sq_eq_weighted_step_sum] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change pairing2 _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [hComp29, finite_place_invariant_under_add_multiple W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end HeightEstimateModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
