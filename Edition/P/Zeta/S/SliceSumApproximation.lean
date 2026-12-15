/- Reading edition
Establishes layout-size subadditivity, singleton-family gathering identities, and
zero-moment centering to approximate a gathered weight element by the finite box sum of
its representative slices within inverse-power distance.
-/

module

public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.ChangeOfVariablesGramBound
public import P.Zeta.R.ReductionApproxLinearity
public import P.Zeta.G.GatheredPointGramLowerBounds
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.F.FiltrationConstructionsAndMaps
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SliceDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restricted_scheme_le (E : ZeroDensityData2 L) (f : DepthProfile L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    restrictScheme E f A τ j ≤ f τ j := by
  unfold restrictScheme
  split_ifs <;> omega

theorem total_size_restrict_add_slice_le (E : ZeroDensityData2 L) (f : DepthProfile L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.total_layout_size_le (restrictScheme E f A) + E.total_layout_size_le (sliceScheme E f V) ≤ E.total_layout_size_le f := by
  unfold ZeroDensityData2.total_layout_size_le sliceScheme restrictScheme
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem level_admissible_mono (E : ZeroDensityData2 L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.AdmissibleModulus m r q) : E.AdmissibleModulus m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem joint_nondegenerate_option_empty (E : ZeroDensityData2 L) {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector E.w.D q} (hX : Uniform2 X) :
    E.jointlyNondegenerate (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : ResidueVector E.w.D q ≃ (Option Empty → ResidueVector E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact Locality.nondegenerate_comp_equiv hX e

theorem univ_option_empty : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem gathered_sum_option_empty (E : ZeroDensityData2 L) (a : GaloisWeightFamily L) (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q) :
    E.combinedOutput (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.evalOrZero a q X := by
  unfold ZeroDensityData2.combinedOutput coneSum
  rw [univ_option_empty, Finset.toList_singleton]
  simp [MetricCone.box_zero]

theorem gather_at_first_moment_zero (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : GaloisWeightFamily.On2 E.g m a) (hq : IsAdmissibleExtension E.w E.sc m q) (hX : Uniform2 X) :
    (E.ℛ.evalOrZero a q X).mean2 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem centered_eq_self_of_zero_moment (E : ZeroDensityData2 L) {y : E.w.W.M.F} (h : y.mean2 = 0) : y.center2 = y := by
  unfold Filtration2.center2
  rw [h, neg_zero]
  exact Filtration2.translate_zero y

open Classical in
theorem dist_gathered_sum_over_slices_le (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (v : WeightProfile L) (f : DepthProfile L) (X : SampleDomain → ResidueVector E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → GaloisWeightFamily.On2 E.g m (E.weight3 v) →
      (∀ τ j μ, E.weight3 v τ j μ ≤ E.weightLevelSet f τ j μ) → IsAdmissibleExtension E.w E.sc m q → E.AdmissibleModulus m (E.total_layout_size_le f) q → Uniform2 X →
      dist (E.restrictedGather (E.weight3 v) q X) (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ZetaTheory.ZeroDensityData2.gram_bound_of_change_of_variables hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X hMeasurable hMoment hmn hf hon hle hadm hValid hX
  have hEWithinBounds : E.withinBounds c₁ := ZeroDensityData2.withinBounds.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.depth6 := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.depth6 := by omega
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ hOneLeZ (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ hOneLeZ (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have hETSqLeXSq : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.width_params_exist.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hZPos.le hZT _)
  have hShiftChainOfOn : ∀ a : GaloisWeightFamily L, GaloisWeightFamily.On2 E.g m a → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun a ha => ⟨hMeasurable, hmn, E.g, E.width_params_exist, E.hAdmit, ha⟩
  have hProfileOnSections : ∀ s, GaloisWeightFamily.On2 E.g m (E.weight3 (restrictWeights2 E v s)) := fun s => profile_on_weight_restrict E hon s
  have hProfileOnSubspaces : ∀ V, GaloisWeightFamily.On2 E.g m (E.weight3 (E.restrictToClass v V)) := by
    intro V
    rw [← restrict_weights_singleton]
    exact profile_on_weight_restrict E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.restrictedGather (E.weight3 (restrictWeights2 E v (insert V s))) q X) (E.restrictedGather (E.weight3 (E.restrictToClass v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.restrictedGather (E.weight3 (restrictWeights2 E v s)) q X) Y := by
    intro s V hV Y
    have hab : GaloisWeightFamily.On2 E.g m (E.weight3 (restrictWeights2 E v s) + E.weight3 (E.restrictToClass v V)) := by
      rw [← weight_restrict_insert E v hV]
      exact hProfileOnSections _
    rw [weight_restrict_insert E v hV]
    set a := E.weight3 (restrictWeights2 E v s) with hAEq6
    set b := E.weight3 (E.restrictToClass v V) with hBEq4
    have hA : GaloisWeightFamily.On2 E.g m a := hProfileOnSections s
    have hB : GaloisWeightFamily.On2 E.g m b := hProfileOnSubspaces V
    set ya := E.ℛ.evalOrZero a q X with hya
    set yb := E.ℛ.evalOrZero b q X with hyb
    have h1 : dist (E.S.reduce2 (E.ℛ.evalOrZero (a + b) q X)) (E.S.reduce2 (ya ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.reduceFiltration_dist_le _ _) ?_
      refine le_trans (RealizationSystem.ReductionApproxLinearity.dist_gather_add_box_le E.ℛ hc1 (hShiftChainOfOn a hA) (hShiftChainOfOn b hB) (hShiftChainOfOn _ hab) hadm hX) ?_
      nlinarith
    have hca : ya.center2 = ya := centered_eq_self_of_zero_moment E (gather_at_first_moment_zero E hMeasurable hmn hA hadm hX)
    have hcb : yb.center2 = yb := centered_eq_self_of_zero_moment E (gather_at_first_moment_zero E hMeasurable hmn hB hadm hX)
    have hReducedACentered : (E.S.res.restrictValue ya).center2 = E.S.res.restrictValue ya := by rw [← E.S.res.reduce_centered, hca]
    have hReducedBCentered : (E.S.res.restrictValue yb).center2 = E.S.res.restrictValue yb := by rw [← E.S.res.reduce_centered, hcb]
    have hBoxDistSqBound : dist (E.S.reduce2 (ya ⊞₂ yb)) (E.S.reduce2 ya ⊞₂ E.S.reduce2 yb) ^ 2 ≤
        2 * (pairing2 (E.S.reduce2 ya) (E.S.reduce2 yb) - pairing2 ya yb) := by
      have h := ZetaTheory.ImportedHeightTransferSite.dist_reduce_boxAdd_sq_le E.S.res ya yb
      rw [hReducedACentered, hReducedBCentered, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 ya yb :=
      RealizationSystem.GatheredGramLowerBounds.gram_gather_gather_lower_bound E.ℛ hc1 (hShiftChainOfOn a hA) (hShiftChainOfOn b hB) hadm hadm hX hX
    have hVAux := total_size_restrict_add_slice_le E f hV
    have hLayoutSumLeZCube : ((E.total_layout_size_le (restrictScheme E f s) + E.total_layout_size_le (sliceScheme E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := total_size_le_cube_div_four E hMoment hf
      have h4 : ((E.total_layout_size_le (restrictScheme E f s) + E.total_layout_size_le (sliceScheme E f V) : ℕ) : ℝ) ≤ (E.total_layout_size_le f : ℝ) := by
        exact_mod_cast hVAux
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have hLayoutSumValid : E.AdmissibleModulus m (E.total_layout_size_le (restrictScheme E f s) + E.total_layout_size_le (sliceScheme E f V)) q := level_admissible_mono E hVAux hValid
    have hXAux := joint_nondegenerate_option_empty E hX
    have hpr : ∀ i : Option Empty,
        prob (fun ω => E.upper_companion (E.total_layout_size_le (restrictScheme E f s) + E.total_layout_size_le (sliceScheme E f V)) ((fun _ => X) i) ω ≠
          E.matrixCombine 1 (E.total_layout_size_le (restrictScheme E f s) + E.total_layout_size_le (sliceScheme E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [Locality.prob_eq_zero]
      · have := E.sc.tauPos
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [ZeroDensityData2.matrixCombine, univ_option_empty, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have hBLeLayout : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.weightLevelSet (sliceScheme E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [hBEq4]
      rw [← restrict_weights_singleton]
      exact weight_restrict_le_level_set E hle {V} τ j μ'
    have ho := hc₁ E hEWithinBounds (μ := Empty) m (restrictScheme E f s) (sliceScheme E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hMeasurable hMoment hmn
      (fun τ j => (restricted_scheme_le E f s τ j).trans (hf τ j)) (fun τ j => (restricted_scheme_le E f {V} τ j).trans (hf τ j))
      (restrict_scheme_disjoint_slice E f f hV) hLayoutSumLeZCube (fun _ => ⟨hMeasurable, hmn, hMoment, hA, hadm⟩) (fun _ => ⟨hMeasurable, hmn, hMoment, hB, hadm⟩)
      (fun _ => weight_restrict_le_level_set E hle s) hBLeLayout (fun _ => hLayoutSumValid) (fun _ => hLayoutSumValid) hXAux hXAux hpr
    rw [gathered_sum_option_empty, gathered_sum_option_empty, ← hx2] at ho
    have h2 : dist (E.S.reduce2 (ya ⊞₂ yb)) (E.S.reduce2 ya ⊞₂ E.S.reduce2 yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.reduce2 (ya ⊞₂ yb)) (y := E.S.reduce2 ya ⊞₂ E.S.reduce2 yb)
      nlinarith
    have h3 : dist (E.S.reduce2 ya ⊞₂ E.S.reduce2 yb) (E.S.reduce2 yb ⊞₂ Y) ≤ dist (E.S.reduce2 ya) Y := by
      rw [MetricCone.box_comm (E.S.reduce2 yb) Y]
      have h := MetricCone.dist_box_eq_of_compatible (E.S.reduce2 ya) (E.S.reduce2 yb) Y (E.S.reduce2 yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.reduce2 (E.ℛ.evalOrZero (a + b) q X)) (E.S.reduce2 (ya ⊞₂ yb))
      (E.S.reduce2 ya ⊞₂ E.S.reduce2 yb) (E.S.reduce2 yb ⊞₂ Y)
    show dist (E.S.reduce2 (E.ℛ.evalOrZero (a + b) q X)) (E.S.reduce2 yb ⊞₂ Y) ≤ 3 * x + dist (E.S.reduce2 ya) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.restrictedGather (E.weight3 (restrictWeights2 E v l.toFinset)) q X)
          ((l.map fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.weight3 (restrictWeights2 E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [ZeroDensityData2.weight3, restrictWeights2]
      rw [h0]
      show dist (E.S.res.restrictValue (E.ℛ.evalOrZero 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.degree_reduce 0).2
      unfold MetricCone.norm2 at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.siteImage.toList E.siteImage.nodup_toList
  rw [Finset.toList_toFinset, weight_restrict_all_reps, Finset.length_toList] at hfin
  have hcard := reps_card_le_Z_sq E
  have hTaggedRowsDistBound : dist (E.restrictedGather (E.weight3 v) q X) (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans hTaggedRowsDistBound ?_
  have hZPowPos : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have hThreeDivZLeOne : 3 / E.Z ≤ 1 := by
    rw [div_le_one hZPos]
    linarith [E.hundred_le]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right hThreeDivZLeOne (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end ZetaTheory.ZeroDensityData2.SliceDecomposition

end
