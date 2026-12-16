/- Reading edition
Studies integrated step dimensions of column spans, proving integrability, Lipschitz and
convexity bounds, additivity on standard schemes, shift formulas and convergence of
dimensions from integrated limits.
-/

module
public import P.Auxiliary.N.NormalizedStepDimensionIntegral
import P.Auxiliary.C.ColumnSpanProfileIntegrals

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ColumnSpan
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integrated_column_dimension_eq_integral {N : Type} [SizedIndex N] [DecidableEq N] (F : PartitionPath N → M.F) (s : PathScheme N ρ κ) :
    integratedColumnDimension F s = integratedStepDimension s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold integratedColumnDimension
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem mapVector_one (U : M.Sub Unit) : SubmoduleModel.Sub.mapVector (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [SubmoduleModel.Sub.mem_vectorImage]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v)
include hm hWitness
theorem integrable_centered_column_dim (y : κ → M.F) (β : κ → ℝ) : Integrable (normalizedStepDimension v y β) := by
  rw [integrand_eq_dim_sub_rank hm hWitness]; exact Filtration2.integrable_val_step_sub _
theorem column_integral_eq_translate (y : κ → M.F) (β : κ → ℝ) : integratedStepDimension v y β = integratedStepDimension v (fun i => (y i).translate2 (β i)) 0 := by
  simp only [integratedStepDimension, normalizedStepDimension, Filtration2.step_translate, Pi.zero_apply, sub_zero]
theorem abs_column_integral_sub_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : |integratedStepDimension v y β - integratedStepDimension v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, integratedStepDimension v z 0 - integratedStepDimension v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => Filtration2.integrable_rel_step (z i) (z' i)
    rw [integratedStepDimension, integratedStepDimension, ← integral_sub (integrable_centered_column_dim hm hWitness z 0) (integrable_centered_column_dim hm hWitness z' 0)]
    calc _ ≤ ∫ b, ∑ i, ValuedLattice.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrable_centered_column_dim hm hWitness z 0).sub (integrable_centered_column_dim hm hWitness z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [normalizedStepDimension] using
                dim_columnSpan_sub_le_sum_rel v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, ValuedLattice.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          Filtration2.integral_rel_step_le_dist (FiniteRankModel.lattice_unitDim_eq.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).translate2 (β i)) fun i => (y' i).translate2 (β i)
  simp only [Filtration2.dist_translate_translate, ← column_integral_eq_translate hm hWitness] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem column_integral_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * integratedStepDimension v y β := by
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, firstMoment_eq_columnSpanFiltration hm hWitness, columnSpanFiltration_smul, Filtration2.degree_smul]
theorem convex_on_column_integral_shifts (y : κ → M.F) : ConvexOn ℝ Set.univ (integratedStepDimension v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := Filtration2.firstMoment_mono
    (columnSpanFiltration_convex_step_le hWitness y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [Filtration2.degree_box, Filtration2.degree_smul, Filtration2.degree_smul, ← firstMoment_eq_columnSpanFiltration hm hWitness, ← firstMoment_eq_columnSpanFiltration hm hWitness,
    ← firstMoment_eq_columnSpanFiltration hm hWitness] at this
end

theorem two_column_integral_eq_integral_max (hm : M.mass2 = 1) (y y' : M.F) (ϑ : ℝ) :
    integratedStepDimension (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂Filtration2.jointMeasure y y' := by
  have hWitness : HasStandardBasisColumns (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := columnSpanFiltration hWitness (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (columnSpanFiltration_step hWitness _ _ b).trans ?_
    simp [columnSpan, iSup_bool_eq, mapVector_one, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.extendedGroupLaw = (Filtration2.jointMeasure y y').map fun p => max p.1 (p.2 + ϑ) := Filtration2.extendedGroupLaw_eq_of_tail J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := Filtration2.jointMeasure y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Filtration2.jointMeasure_Ici_prod_Ici, Filtration2.jointMeasure_Ici_prod_univ,
      Filtration2.jointMeasure_univ_prod_Ici] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [ValuedLattice.val_sup_add_val_inf2 (y.step a) (y'.step (a - ϑ))]
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, Filtration2.mean2, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem identity_column_integral_eq_sum [DecidableEq ρ] (hm : M.mass2 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    integratedStepDimension (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).mean2 + β j) := by
  have e : ∀ j, (y j).mean2 + β j = ∫ b, (val (((y j).translate2 (β j)).step b) -
      if b < 0 then mass2 (M.Sub Unit) else 0) := fun j => by
    rw [← Filtration2.firstMoment_eq_integral, Filtration2.degree_translate, FiniteRankModel.lattice_unitDim_eq, hm, mul_one]
  simp only [e, integratedStepDimension]
  rw [← integral_finsetSum _ fun j _ => Filtration2.integrable_val_step_sub _]
  congr 1; funext b
  simp only [normalizedStepDimension, dim_columnSpan_one2, Filtration2.step_translate, FiniteRankModel.val_eq_dim, FiniteRankModel.lattice_unitDim_eq, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem tendsto_column_dim_of_integral_limits {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteRankModel.{u} K) (hM : ∀ i, (M i).mass2 = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteRankModel.{u} K) (hN : N.mass2 = 1) (z : A → N.F) (hInPolar : ∀ a b, (z a).extendedGroupLaw {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      HasStandardBasisColumns v → Tendsto (fun i => integratedStepDimension v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (integratedStepDimension v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteRankModel.size2 (columnSpan v fun k => (a k).elim ⊤ (indexedStep (y i)))) l
      (𝓝 (FiniteRankModel.size2 (columnSpan v fun k => (a k).elim ⊤ (indexedStep z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : FiniteRankModel.{u} K} (w : A → L.F),
      FiniteRankModel.size2 (columnSpan v fun k => (a k).elim ⊤ (indexedStep w)) =
      columnSpanProfile v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold columnSpanProfile
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [indexedStep, Filtration2.zero_step]
  have hI : ∀ {L : FiniteRankModel.{u} K} (hL : L.mass2 = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, columnSpanProfile v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (integratedStepDimension (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          integratedStepDimension (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => integral_columnSpanProfile (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendsto_zero_of_interval_integrals (g := fun i => columnSpanProfile v (fun k => (a' k).elim 0 (y i)) β)
    (G := columnSpanProfile v (fun k => (a' k).elim 0 z) β) (fun i => columnSpanProfile_antitone _ _ _) (columnSpanProfile_antitone _ _ _)
    (continuousAt_columnSpanProfile _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [Filtration2.zero_step, (Set.mem_Iio.1 hc).le]
    | some p => simpa using Filtration2.continuousAt_val_step_of_no_atom (z p.1) (hInPolar p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := fromCols_one_has_basis_columns (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [SizedIndex N] [DecidableEq N] {M : FiniteRankModel.{u} ℚ} (hm : M.mass2 = 1) (Q : PartitionPath N → Prop)
  (F : PartitionPath N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem centered_column_dim_block_decomp {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (b : ℝ) : normalizedStepDimension t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      normalizedStepDimension s.v (fun i => F (s.x i)) s.β b + normalizedStepDimension s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteRankModel.size2 (columnSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteRankModel.size2 (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteRankModel.size2 (columnSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [normalizedStepDimension, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem integrated_column_dimension_sum {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (h : s.IsStandard Q) (h' : s'.IsStandard Q) :
    integratedColumnDimension F (s.directSum s') = integratedColumnDimension F s + integratedColumnDimension F s' := by
  simp only [integrated_column_dimension_eq_integral, PathScheme.directSum, PathScheme.glueWith, integratedStepDimension]
  rw [← integral_add (integrable_centered_column_dim hm h.2 _ _) (integrable_centered_column_dim hm h'.2 _ _)]
  congr 1; funext b
  rw [centered_column_dim_block_decomp, dim_columnSpan_blockDiagonal]
  simp
theorem column_dimension_le_of_factorization {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsStandard Q)
    (h' : s'.IsStandard Q) (e : p * p' = 1) (e' : p' * p = 1) (hWitness : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integratedColumnDimension F s' ≤ integratedColumnDimension F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : intMatrixCast ℚ p' * intMatrixCast ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  refine integral_mono (integrable_centered_column_dim hm h'.2 _ _) (integrable_centered_column_dim hm h.2 _ _) fun b => ?_
  simp only [normalizedStepDimension, hc]
  refine sub_le_sub_right ?_ _
  rw [hWitness, Matrix.mul_assoc, ← map_columnSpan, dim_map_eq_of_left_inv hp]
  refine dim_mono (columnSpan_mul_le _ _ fun i i' hIdxRel => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' hIdxRel
  rw [hx]; exact (F _).anti (by linarith)
theorem column_dimension_sum_le_glue {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : PathScheme N ρ' κ') (h : s.IsStandard Q) (h' : s'.IsStandard Q) (h'' : (s.glueWith w s').IsStandard Q) :
    integratedColumnDimension F (s.directSum s') ≤ integratedColumnDimension F (s.glueWith w s') := by
  rw [integrated_column_dimension_sum hm Q F s s' h h']
  simp only [integrated_column_dimension_eq_integral, PathScheme.glueWith, integratedStepDimension]
  rw [← integral_add (integrable_centered_column_dim hm h.2 _ _) (integrable_centered_column_dim hm h'.2 _ _)]
  refine integral_mono ((integrable_centered_column_dim hm h.2 _ _).add (integrable_centered_column_dim hm h'.2 _ _))
    (integrable_centered_column_dim hm h''.2 _ _) fun b => ?_
  have := add_dim_le_dim_columnSpan_triangular s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [centered_column_dim_block_decomp]
  linarith
theorem column_dimension_add_constant_shift [DecidableEq ρ] (s : PathScheme N ρ κ) (c : ℝ) (h : s.IsStandard Q) :
    integratedColumnDimension F (s.withShifts fun i => s.β i + c) = integratedColumnDimension F s + Fintype.card ρ * c := by
  have hWitness : HasStandardBasisColumns s.v := h.2
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  simp only [PathScheme.withShifts]
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, firstMoment_eq_columnSpanFiltration hm hWitness, columnSpanFiltration_add_const, Filtration2.degree_translate, FiniteRankModel.lattice_unitDim_pi, hm]
  ring
theorem column_dimension_scale_column [DecidableEq κ] (s : PathScheme N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integratedColumnDimension F (s.scaleColumn i q 0) = integratedColumnDimension F s := by
  have e : ∀ U : κ → M.Sub Unit, columnSpan (s.scaleColumn i q 0).v U = columnSpan s.v U := fun U => by
    unfold columnSpan
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [PathScheme.scaleColumn] using mapVector_mul_of_ne_zero (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [PathScheme.scaleColumn, hk]
  simp only [integrated_column_dimension_eq_integral, integratedStepDimension, normalizedStepDimension, e]
  simp [PathScheme.scaleColumn]
end Laws

end AuxiliaryTheory
