/- Reading edition
Treats the single-digit case, relating shell points to layer support sums by controlled
approximation, and bounds the squared norm of interpolated layer sums by a node energy
plus the auxiliary norm.
-/

module
public import P.Zeta.D.DigitLayerSupportSums
public import P.Zeta.L.LevelOneInterpolationEnergy
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.F.FlatSubconesForDigitSupports
public import P.ZeroEstimates.F.FibreInterpolationSquaredNormBound
public import P.PrimeCoordinates.M.MassNormalizedLevelSpanInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.EnergyBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}

private theorem slotCompression_zero_level_one (x : ZMod (p ^ 1)) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold slotCompression
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem digitLinearCombination_level_one (a : Fin (r + 1) → ZMod (p ^ 1)) (e : SampleDomain → Fin (r + 1) → ZMod p) :
    digitLinearCombination 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [digitLinearCombination, ratio_scalar_descends, Function.comp_apply, ZeroEstimates.Cone.ConeSlice.slotCompression_zero_cast le_rfl]
  simp only [slotCompression_zero_level_one]

private theorem nondegenerate_cast_level_one {e : SampleDomain → Fin (r + 1) → ZMod p} (he : Uniform2 e) :
    Uniform2 fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have hPNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (uniform_fibers_surjective_add_hom ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem cut_out_in_weight_idempotent (f : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (ZeroEstimates.cut2 p f) = ZeroEstimates.cut2 p f := by
  unfold ZeroEstimates.cut2
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem layered_digit_sum_cut_out_in_weight (S : Scheme2 D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
    ZeroEstimates.layeredDigitSum S n (fun m => ZeroEstimates.cut2 p (a m)) E = ZeroEstimates.layeredDigitSum S n a E := by
  unfold ZeroEstimates.layeredDigitSum
  congr 1
  funext m
  congr 1
  funext μ
  unfold ZeroEstimates.cut2
  by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem controlledApprox_level_one_sum (S : Scheme2 D) {E : Fin (r + 1) → SampleDomain → ZMod (p ^ (0 + 1))} (hE : Uniform2 fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, ZeroEstimates.IsDecreasingProfile 1 (γ α)) :
    PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (0 + 1) E) (coneSum Finset.univ fun α => ZeroEstimates.layeredDigitSum S 1 (γ α) (ratio_scalar_descends (g α) E))
      (coneSum Finset.univ fun α => D.digitPartition (ZeroEstimates.cut2 p (γ α 0)) (digitLinearCombination 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.hScaledBound8
  have hl : ∀ α, Uniform2 (ratio_scalar_descends (g α) E) := by
    intro α
    exact ((nondegenerate_family_iff (E := fun α ω => ratio_scalar_descends (g α) E ω)).1 (ShearSymmetry.nondegenerate_unit_matrix_transform hE hg)).1 α
  have hx : ∀ α, PrimeCoordinates.Invariant2 (ratio_scalar_descends (g α) E) (ZeroEstimates.layeredDigitSum S 1 (γ α) (ratio_scalar_descends (g α) E)) := fun α =>
    ZeroEstimates.Cone.ConeSlice.fixedByStabilizer_layeredDigitSum S (hγ α) (hl α)
  have hControlledApprox : ∀ α, PrimeCoordinates.ControlledApprox (prefixPartitionSum W (0 + 1) (ratio_scalar_descends (g α) E)) (ZeroEstimates.layeredDigitSum S 1 (γ α) (ratio_scalar_descends (g α) E))
      (weighted_digit_sum_mem D (0 + 1) (fun i => ZeroEstimates.cut2 p (γ α i)) (ratio_scalar_descends (g α) E)) := fun α =>
    ZeroEstimates.Cone.cone_construction_compatible S (hγ α) (hl α)
  have key := chart2 hE g hg (fun α i => ZeroEstimates.cut2 p (γ α i)) (fun α i => ZeroEstimates.Cone.ConeSlice.admissible_cut_out (hγ α) i)
    (fun α => ZeroEstimates.layeredDigitSum S 1 (γ α) (ratio_scalar_descends (g α) E)) hx hControlledApprox hp
  simpa only [zero_add, Finset.range_one, finsetBoxSum_singleton] using key

private theorem controlledApprox_shellPoint_layerSum (S : Scheme2 D) {e : SampleDomain → Fin (r + 1) → ZMod p} (he : Uniform2 e) (a : ProfileFamily r)
    (ha : ∀ α, ZeroEstimates.IsDecreasingProfile 1 (a α)) (w : IntegralProjectivePoint) :
    PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (nodeShellPoint S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (layerSupportSum D (fun i => a i 0) e w) := by
  have hE := nondegenerate_cast_level_one (r := r) he
  cases w with
  | none =>
    have key := controlledApprox_level_one_sum S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [nodeShellPoint, infinityShellPoint, ZeroEstimates.Cone.coneSum2]
      congr 1
      funext α
      congr 1
      funext ω
      simp [ratio_scalar_descends, Matrix.one_apply]
    · simp only [layerSupportSum]
      congr 1
      funext α
      congr 1
      rw [digitLinearCombination_level_one]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (pascalShiftMatrix r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_binomial_matrix]; exact isUnit_one)
    have key := controlledApprox_level_one_sum S hE _ hg a ha
    convert key using 2
    · simp only [nodeShellPoint, finiteShellPoint, ZeroEstimates.Cone.coneSum2]
      congr 1
    · simp only [layerSupportSum]
      congr 1
      funext α
      congr 1
      rw [digitLinearCombination_level_one]
      funext ω
      simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix, map_mul, map_pow, map_natCast, map_intCast]

private def cutLinearTable (p r : ℕ) (ω c : ℝ → ℝ≥0) : ProfileFamily r :=
  fun i m => ZeroEstimates.cut2 p (linearRowTable r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c) i m)

private theorem norm_sq_interp_layerSum_le_aux (S : Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) {e : SampleDomain → Fin (r + 1) → ZMod p}
    (he : Uniform2 e) {Δ : Type} {Z' : SampleDomain → Δ} (hZZPrime : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, isAdmissibleWeight p (ω v)) (hc : ∀ v, isAdmissibleWeight p (c v))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => layerSupportSum D (tiltedWeight2 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      nodeEnergyBound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        norm2 (fibreInterp p N y s) ^ 2 := by
  set Z : SampleDomain → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with blockMatrix
  have hZNondeg : Uniform2 Z := nondegenerate_cast_level_one he
  have hZeroDigitEqE : ∀ ω α, slotCompression p 0 (Z ω α) = e ω α := fun ω α => ZeroEstimates.Cone.ConeSlice.slotCompression_zero_cast le_rfl _
  have hZIndepOther : Indep Z Z' := hZZPrime.mono (fun ω ω' h => by simp only [blockMatrix, h]) (fun _ _ h => h)
  have hIntervalMeasurable : MeasurableSet (AuxiliaryTheory.CoordinateModels.admissibleWindow p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, IsDecreasingTable 1 (cutLinearTable p r (ω v) (c v)) := by
    intro v i
    obtain ⟨omegaLower, omegaUpper, hOmegaBound⟩ := hω v
    obtain ⟨hCCondition, cUpper, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * omegaUpper + cUpper, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ hIntervalMeasurable
      unfold linearRowTable ZeroEstimates.Cone.prefixProfile
      split_ifs
      · exact (omegaLower.const_smul _).add hCCondition
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold cutLinearTable ZeroEstimates.cut2
      by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ omegaUpper := hOmegaBound ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ cUpper := hBc ⟨μ, hμ, rfl⟩
        unfold linearRowTable ZeroEstimates.Cone.prefixProfile
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold cutLinearTable ZeroEstimates.cut2 linearRowTable ZeroEstimates.Cone.prefixProfile
      simp
    · unfold cutLinearTable ZeroEstimates.cut2 linearRowTable ZeroEstimates.Cone.prefixProfile
      have : ¬ m < 1 := by omega
      simp [this]
  have hCombinedZEval : ∀ v, nodeShellPoint S 1 (linearRowTable r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v))) Z (ℓ v) =
      nodeShellPoint S 1 (cutLinearTable p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [nodeShellPoint, infinityShellPoint, ZeroEstimates.Cone.coneSum2, Function.comp_apply]
      congr 1
      funext α
      exact (layered_digit_sum_cut_out_in_weight S 1 _ _).symm
    | some u =>
      simp only [nodeShellPoint, finiteShellPoint, ZeroEstimates.Cone.coneSum2]
      congr 1
      funext α
      exact (layered_digit_sum_cut_out_in_weight S 1 _ _).symm
  have hCombinedEEval : ∀ v, layerSupportSum D (tiltedWeight2 r (ω v) (c v)) e (ℓ v) =
      layerSupportSum D (fun i => cutLinearTable p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have hZeroEqCutOut : ∀ i, cutLinearTable p r (ω v) (c v) i 0 = ZeroEstimates.cut2 p (tiltedWeight2 r (ω v) (c v) i) := by
      intro i
      simp [cutLinearTable, linearRowTable, tiltedWeight2, ZeroEstimates.Cone.prefixProfile]
    cases ℓ v with
    | none => simp only [layerSupportSum, hZeroEqCutOut, cut_out_in_weight_idempotent]
    | some u => simp only [layerSupportSum, hZeroEqCutOut, cut_out_in_weight_idempotent]
  have hZFamilyNondeg : Uniform2 fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := hZNondeg
  obtain ⟨B, hB, hBSpec⟩ := Uniform2.exists_representative_of_blocks hZFamilyNondeg hZIndepOther
  obtain ⟨auxFamily, hStepLevelCondition, -, -, hoff, hResidueSum⟩ := exists_opposite_family_residue_sum (W := W) hZFamilyNondeg hB
  have hfd : ∀ x : W.M.F, Invariant2 e x → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W 1 fun α ω => Z ω α) auxFamily x := by
    intro x hx
    refine hResidueSum 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [hZeroDigitEqE] using this
  have hPrefixCancels : ∀ v, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W 1 fun α ω => Z ω α) auxFamily (nodeShellPoint S 1 (cutLinearTable p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((nodeShellPoint_fixedByStabilizer S (hT v) hZNondeg (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [blockMatrix, h]
  have hCancelsOnN : ∀ v ∈ N, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W 1 fun α ω => Z ω α) auxFamily
      (nodeShellPoint S 1 (cutLinearTable p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v hWitness =>
    hStepLevelCondition.compatible_box (hPrefixCancels v) (hoff _ ((hy v hWitness).agreeOff hBSpec))
  have hControlledApprox : ∀ v ∈ N, PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W 1 fun α ω => Z ω α)
      (layerSupportSum D (fun i => cutLinearTable p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (nodeShellPoint S 1 (cutLinearTable p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v hWitness
    have hfb := digitSupport_polar_and_fixed (D := D) he (γ := fun i => cutLinearTable p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (gram_le_and_approx_box_of_approx hStepLevelCondition (hPrefixCancels v) (hoff _ ((hy v hWitness).agreeOff hBSpec))
      (DigitPartitions.controlled_approx_symm (controlledApprox_shellPoint_layerSum S he _ (hT v) (ℓ v))) (DigitPartitions.controlled_refl _ _)).2 ?_
    rw [gram_eq_zero_of_indep hZIndepOther (nodeShellPoint_inFixedPolar S (hT v) hZNondeg (ℓ v)) (nodeShellPoint_fixedByStabilizer S (hT v) hZNondeg (ℓ v)) (hy v hWitness),
      gram_eq_zero_of_indep hZZPrime hfb.1 hfb.2 (hy v hWitness)]
  have h1 := (fibre_interp_norm_le_and_control hStepLevelCondition N hCancelsOnN hControlledApprox s).1
  have h2 := norm_sq_fibreInterp_le_level_one S hW hZNondeg hZIndepOther N ω c hω hc ℓ hℓ hy s
  simp only [← hCombinedZEval] at h1
  simp only [hCombinedEEval]
  exact (pow_le_pow_left₀ (normOf_nonneg _) h1 2).trans h2


theorem norm_sq_interp_layerSum_le (hW : ZeroEstimates.StandardWindowConventions) (S : Scheme2 D) {e : SampleDomain → Fin (r + 1) → ZMod p} (he : Uniform2 e)
    {Δ : Type} {Z' : SampleDomain → Δ} (hZZPrime : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, isAdmissibleWeight p (ω v)) (hc : ∀ v, isAdmissibleWeight p (c v))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => layerSupportSum D (tiltedWeight2 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      nodeEnergyBound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        norm2 (fibreInterp p N y s) ^ 2 :=
  norm_sq_interp_layerSum_le_aux S hW he hZZPrime N ω c hω hc ℓ hℓ hy s

end ZetaTheory.ProjectiveLineShells.EnergyBounds
