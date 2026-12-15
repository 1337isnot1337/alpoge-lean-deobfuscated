/- Reading edition
Proves points from valid tables vanishing on the window have nonnegative gram pairing with
model points, by writing points as generator sums over primitive vectors and comparing log
inner products.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.CoordinateModels.L.LowBlockFiltrationEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints.GramPositivity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells.StandardDigitPoints

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem dependent_primitive_unit_multiple {c c' : LevelVector p 0} (hc : IsPrimitive2 c) (hc' : IsPrimitive2 c')
    (h : ¬ LinearIndependent (ZMod p) ![reduceCoeffs c, reduceCoeffs c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := isPrimitive_iff.1 hc
  have hy := isPrimitive_iff.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hSTRelation⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => hSTRelation h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : reduceCoeffs c' = b • reduceCoeffs c := by
    have : t • reduceCoeffs c' = -(s • reduceCoeffs c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hbNeZero : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := digits_bijective (p := p) (0 + 1)
  obtain ⟨beta, hCompressionEqConst⟩ := hbij.2 fun _ => b
  have hd : slotCompression p 0 beta = b := congrFun hCompressionEqConst 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), slotCompression p 0 x = slotCompression p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit beta := (isUnit_iff_digit_zero_ne_zero (p := p) (n := 0) beta).2 (by rw [hd]; exact hbNeZero)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [reduceCoeffs, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, digit_zero_mul, hd]

omit [W.IsDense] in
private theorem indep_of_reductions_lin_indep {c c' : LevelVector p 0} (h : LinearIndependent (ZMod p) ![reduceCoeffs c, reduceCoeffs c']) :
    Indep (coordForm ι c) (coordForm ι c') := by
  have hu := nondegenerate_of_independent_mod_p (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := Locality.nondegenerate_comp_equiv hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (nondegenerate_pair_iff.1 hu2).2.2

omit [W.IsDense] in
private theorem log_inner_window_eq_integral {f : ℝ → ℝ≥0} (hf : isWindowWeight p f) : logInner p f (windowOne p) = logIntegral p f := by
  unfold logInner logIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ admissibleWindow p
  · simp [windowOne, Set.indicator_of_mem hμ]
  · simp [windowOne, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem gram_generator_zero_of_orthogonal {c c' : LevelVector p 0} (hc : IsPrimitive2 c) (hc' : IsPrimitive2 c') {f f' : ℝ → ℝ≥0} (hf : isWindowWeight p f)
    (hf' : isWindowWeight p f') (hff : logInner p f f' = 0) :
    pairing2 (S.G f 1 1 (coordForm ι c)) (S.G f' 1 1 (coordForm ι c')) = 0 := by
  have hE : Uniform2 (coordForm ι c) := nondegenerate_of_primitive hc
  have hRenamed : Uniform2 (coordForm ι c') := nondegenerate_of_primitive hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduceCoeffs c, reduceCoeffs c']
  · have hi := indep_of_reductions_lin_indep (ι := ι) hli
    have hx := (S.generator_cone_flat_polar_fixed (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.generator_cone_flat_polar_fixed (n := 1) hRenamed).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact gram_eq_zero_of_indep hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := dependent_primitive_unit_multiple hc hc' hli
    have e : coordForm ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * coordForm ι c ω := linear_form_smul ι _ _
    rw [e, S.generator_unit_invariant hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem gram_generator_aux_nonneg {c c' : LevelVector p 0} (hc : IsPrimitive2 c) (hc' : IsPrimitive2 c') {f : ℝ → ℝ≥0} (hf : isWindowWeight p f) :
    0 ≤ pairing2 (S.G f 1 1 (coordForm ι c)) (combined_hypotheses D 1 (coordForm ι c')) := by
  have hE : Uniform2 (coordForm ι c) := nondegenerate_of_primitive hc
  have hRenamed : Uniform2 (coordForm ι c') := nondegenerate_of_primitive hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduceCoeffs c, reduceCoeffs c']
  · have hi := indep_of_reductions_lin_indep (ι := ι) hli
    have hx := (S.generator_cone_flat_polar_fixed (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.generator_cone_flat_polar_fixed (n := 1) hRenamed).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (gram_eq_zero_of_indep hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := dependent_primitive_unit_multiple hc hc' hli
    have e : coordForm ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * coordForm ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (linear_form_smul ι (β : ZMod (p ^ (0 + 1))) c) ω
      show tripleForm _ ι c ω = _ * tripleForm _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.generator_unit_invariant hf le_rfl _ hRenamed]
    have hK := (S.generator_cone_flat_polar_fixed (n := 1) hRenamed).1
    have hGf : S.G f 1 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.coneGenerators 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have hScaledCoordMemCone : S.G (windowOne p) 1 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.coneGenerators 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨windowOne p, 1, isWindowWeight_windowOne, le_rfl, rfl⟩)
    have hR : combined_hypotheses D 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.coneGenerators 1 (coordForm ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ hScaledCoordMemCone _ hR _ hGf
    rw [S.generator_box_complement_eq_partition hRenamed, inner_comm, S.gram_partition_generator hf le_rfl hRenamed, S.gram f (windowOne p) 1 1 1 _ hf isWindowWeight_windowOne le_rfl le_rfl hRenamed,
      log_inner_window_eq_integral hf] at e2
    norm_num at e2
    linarith

private theorem correction_sum_eq_block_add (hWithin4 : withinBounds p γ lam) (d : ℕ) :
    (coneSum (Finset.range d) fun l => S.co γ lam 1 (coordForm ι (basisVector l : LevelVector p 0))) =
      S.finiteBlockFiltration (lam • windowOne p - γ) ι (low p 0 d) ⊞₂ lam • coneSum (Finset.range d) fun l => combined_hypotheses D 1 (coordForm ι (basisVector l : LevelVector p 0)) := by
  have hγ' : isWindowWeight p (lam • windowOne p - γ) := (isWindowWeight.smul isWindowWeight_windowOne lam).sub2 hWithin4.pf.1.1
  have hU : Uniform2 fun ω (l : Fin d) => coordForm ι (basisVector (l : ℕ) : LevelVector p 0) ω := by
    have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p 0) d
    have e : (fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p 0) l) ω) =
        fun ω (l : Fin d) => coordForm ι (basisVector (l : ℕ) : LevelVector p 0) ω := by
      funext ω l
      rw [NatPrimes.unit_generator_basis_vector]
    rwa [e] at h
  obtain ⟨ℒ, hFamilyProperty, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun (l : Fin d) => coordForm ι (basisVector (l : ℕ) : LevelVector p 0)) hU
  have hDataZ : ∀ l ∈ Finset.range d, S.Z (lam • windowOne p - γ) 1 (coordForm ι (basisVector l : LevelVector p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • windowOne p - γ, 1, hγ', le_rfl, (congrFun (S.generator_full_eq_scheme (lam • windowOne p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • combined_hypotheses D 1 (coordForm ι (basisVector l : LevelVector p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (coneSum (Finset.range d) fun l => S.co γ lam 1 (coordForm ι (basisVector l : LevelVector p 0))) =
      coneSum (Finset.range d) fun l =>
        S.Z (lam • windowOne p - γ) 1 (coordForm ι (basisVector l : LevelVector p 0)) ⊞₂ lam • combined_hypotheses D 1 (coordForm ι (basisVector l : LevelVector p 0)) := rfl
  rw [e1, hFamilyProperty.finsetBoxSum_box hDataZ hR, smul_box_sum, AuxiliaryTheory.CoordinateModels.LowBlockEstimates.block_element_low_eq_box_sum S hγ' d]
  congr 1
  refine finsetBoxSum_congr fun l _ => ?_
  exact (congrFun (S.generator_full_eq_scheme (lam • windowOne p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem basis_vector_mem_low {l d : ℕ} (h : l < d) : (basisVector l : LevelVector p 0) ∈ AuxiliaryTheory.CoordinateModels.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem is_primitive_basis_vector (l : ℕ) : IsPrimitive2 (basisVector l : LevelVector p 0) := by
  rw [isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduceCoeffs, slotCompression] at h1

private def binomialRowVector (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : LevelVector p 0 :=
  ∑ l : Fin (r + 1), (pascalShiftMatrix r (v : ZMod (p ^ (0 + 1))) α l) • (basisVector (l : ℕ) : LevelVector p 0)

omit [Fact p.Prime] in
private theorem binomial_row_diag_eq_one (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (binomialRowVector (p := p) r v α) (α : ℕ) = 1 := by
  unfold binomialRowVector
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [pascalShiftMatrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem binomial_row_primitive (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsPrimitive2 (binomialRowVector (p := p) r v α) := by
  rw [isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceCoeffs, Finsupp.mapRange_apply, binomial_row_diag_eq_one, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [slotCompression] at h1

omit [Fact p.Prime] in
private theorem binomial_row_mem_low (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    binomialRowVector (p := p) r v α ∈ AuxiliaryTheory.CoordinateModels.low p 0 (r + 1) := by
  unfold binomialRowVector
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (basis_vector_mem_low l.2)

omit [Fact p.Prime] in
private theorem binomial_digit_eq_coord_form (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomialMatrix (v : ZMod (p ^ 1)) (digitIndex ι r ω) α) = coordForm ι (binomialRowVector (p := p) r v α) := by
  funext ω
  unfold binomialRowVector coordForm
  rw [MixedLift.direct_sum_transpose_mul_form]
  simp [ratio_scalar_descends, binomialMatrix, Matrix.mulVec, dotProduct, StandardDigitPoints.digitIndex]

omit [W.IsDense] in
private theorem layered_sum_decreasing_eq_generator {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile 1 b) (E : SampleDomain → ZMod (p ^ 1)) :
    ZeroEstimates.layeredDigitSum S 1 b E = S.G (ZeroEstimates.cut2 p (b 0)) 1 1 E := by
  unfold ZeroEstimates.layeredDigitSum
  rw [Finset.range_one, finsetBoxSum_singleton]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem point_as_generator_sum {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (w : IntegralProjectivePoint) :
    ∃ (c : Fin (r + 1) → LevelVector p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, IsPrimitive2 (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      nodeShellPoint S 1 a (digitIndex ι r) w = coneSum Finset.univ fun α => S.G (ZeroEstimates.cut2 p (a (σ α) 0)) 1 1 (coordForm ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => basisVector (α : ℕ), Fin.rev, fun α => is_primitive_basis_vector α, fun α => basis_vector_mem_low α.2,
      Fin.rev_bijective, ?_⟩
    show ZeroEstimates.Cone.coneSum2 S 1 (a ∘ Fin.rev) (digitIndex ι r) = _
    unfold ZeroEstimates.Cone.coneSum2
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [layered_sum_decreasing_eq_generator S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨binomialRowVector r v, id, binomial_row_primitive r v, binomial_row_mem_low r v, Function.bijective_id, ?_⟩
    show ZeroEstimates.Cone.coneSum2 S 1 a (fun ω => binomialMatrix (v : ZMod (p ^ 1)) (digitIndex ι r ω)) = _
    unfold ZeroEstimates.Cone.coneSum2
    congr 1
    funext α
    rw [layered_sum_decreasing_eq_generator S (ha α), binomial_digit_eq_coord_form v α]
    rfl

private theorem basis_vector_primitive (l : ℕ) : IsPrimitive2 (basisVector l : LevelVector p 0) := by
  rw [isPrimitive_iff]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduceCoeffs, slotCompression] at h1

omit [Fact p.Prime] in
private theorem linear_combo_le_low {a : LevelVector p 0} {d : ℕ} (ha : a ∈ AuxiliaryTheory.CoordinateModels.low p 0 d) :
    AuxiliaryTheory.CoordinateModels.linearCombo a 1 ≤ AuxiliaryTheory.CoordinateModels.low p 0 d := by
  unfold AuxiliaryTheory.CoordinateModels.linearCombo
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem gram_double_sum_le {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, pairing2 (u i) (v j) ≤ pairing2 (coneSum s u) (coneSum t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, pairing2 (u i) (v j) ≤ ∑ i ∈ s, pairing2 (u i) (coneSum t v) :=
        Finset.sum_le_sum fun i _ => AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (u i) t v
    _ = ∑ i ∈ s, pairing2 (coneSum t v) (u i) := Finset.sum_congr rfl fun i _ => inner_comm _ _
    _ ≤ pairing2 (coneSum t v) (coneSum s u) := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ s u
    _ = pairing2 (coneSum s u) (coneSum t v) := inner_comm _ _

omit [W.IsDense] in
private theorem log_inner_disjoint_support {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    logInner p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold logInner
  simp [h]

omit [W.IsDense] in
private theorem log_inner_with_complement {f : ℝ → ℝ≥0} (hf : isWindowWeight p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    logInner p f (lam • windowOne p - indicatorWeight U) = lam * logIntegral p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • windowOne p - indicatorWeight U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ admissibleWindow p
      · simp [indicatorWeight, Set.indicator_of_notMem hμ, windowOne, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold logInner logIntegral
  simp_rw [h]
  exact integral_const_mul _ _

private theorem gram_vanishing_ramp_nonneg (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : IntegralProjectivePoint) :
    0 ≤ pairing2 (nodeShellPoint S 1 a (digitIndex ι r) w) (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) u) := by
  have hUT : IsDecreasingTable 1 (descendingProfileFamily r 1 (indicatorWeight U)) := decreasing_profiles_descending_family hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := point_as_generator_sum S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := point_as_generator_sum S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (gram_double_sum_le _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine gram_generator_zero_of_orthogonal S (hc α) (hc' β) (ZeroEstimates.Cone.isWindowWeight_cut (ha _) 0) (ZeroEstimates.Cone.isWindowWeight_cut (hUT _) 0)
    (log_inner_disjoint_support (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [ZeroEstimates.cut2, haU _ 0 μ hμ]
  · simp [ZeroEstimates.cut2, ramp_table_vanish_off _ 0 μ hμ]

private theorem gram_vanishing_tail_nonneg
    (hWithin4 : withinBounds p (indicatorWeight U) lam) {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : IntegralProjectivePoint) :
    0 ≤ pairing2 (nodeShellPoint S 1 a (digitIndex ι r) w) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, hCAux, hσ, hz⟩ := point_as_generator_sum S (ι := ι) ha w
  have hneg := gram_nodeShellPoint_neg_ge_mass S ha (digit_coords_nondegenerate (ι := ι)) w (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1)))
  have hInitialCoordEq : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).neg2 W = indexElement W (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  rw [hInitialCoordEq] at hneg
  set z := nodeShellPoint S 1 a (digitIndex ι r) w with hzDef
  have hDiffWindowWeight : isWindowWeight p (lam • windowOne p - indicatorWeight U) := isWindowWeight.sub2 (isWindowWeight.smul (isWindowWeight_windowOne (p := p)) lam) hWithin4.pf.1.1
  set R := coneSum (Finset.range (r + 1)) fun l => combined_hypotheses D 1 (coordForm ι (basisVector l : LevelVector p 0)) with hRDef
  have hR : 0 ≤ pairing2 z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (gram_double_sum_le _ _ _ _)
    exact gram_generator_aux_nonneg S (hc α) (basis_vector_primitive l) (ZeroEstimates.Cone.isWindowWeight_cut (ha _) 0)
  set Z' := S.finiteBlockFiltration (lam • windowOne p - indicatorWeight U) ι (low p 0 (r + 1)) with hYDef2
  have hDataZ : (lam : ℝ) * hCellDim p 1 a ≤ pairing2 z Z' := by
    rw [hz, inner_comm]
    refine le_trans (le_of_eq ?_) (AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ _ _)
    have e : ∀ α, pairing2 Z' (S.G (ZeroEstimates.cut2 p (a (σ α) 0)) 1 1 (coordForm ι (c α))) =
        (lam : ℝ) * logIntegral p (ZeroEstimates.cut2 p (a (σ α) 0)) := by
      intro α
      have hf : isWindowWeight p (ZeroEstimates.cut2 p (a (σ α) 0)) := ZeroEstimates.Cone.isWindowWeight_cut (ha (σ α)) 0
      rw [inner_comm, ← S.finiteBlockFiltration_linePoint hf (hc α) le_rfl, S.gram_finiteBlockFiltration_low hf hDiffWindowWeight (linear_combo_le_low (hCAux α)),
        logIndex_primitive_line (hc α) le_rfl, log_inner_with_complement hf (fun μ hμ => by simp [ZeroEstimates.cut2, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold hCellDim ZeroEstimates.Cone.mass2
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => logIntegral p (ZeroEstimates.cut2 p (a i 0))).symm
  have hsplit := correction_sum_eq_block_add S (ι := ι) hWithin4 (r + 1)
  unfold Scheme2.tailPart
  erw [hsplit]
  have h1 := inner_box_left_of_compatible z (Z' ⊞₂ lam • R) (lam • indexElement W (initialCoordSet (p ^ (0 + 1)) ι (r + 1)))
  have h2 := inner_box_left_of_compatible z Z' (lam • R)
  rw [inner_smul_right2] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ pairing2 z (indexElement W (initialCoordSet (p ^ (0 + 1)) ι (r + 1))) + hCellDim p 1 a)]

theorem gram_vanishing_model_nonneg (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : IntegralProjectivePoint) :
    0 ≤ pairing2 (nodeShellPoint S 1 a (digitIndex ι r) w) (point2 S U lam ι r u) := by
  have hT := gram_vanishing_ramp_nonneg S (ι := ι) hW hUo hUI ha haU w u
  have hV := gram_vanishing_tail_nonneg S (ι := ι) hWithin4 ha haU w
  unfold point2
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  rw [inner_smul_right2]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints.GramPositivity
