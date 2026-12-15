/- Reading edition
Decomposes affine profiles on disjoint open windows and combines their squared integral
formulas to bound the sum of their self-pairings.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily

public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.S.StepCancellationForBlockFiltration
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.O.OppositeModelPointsAtDistinctResidues
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.L.LevelOneBlockGramNonnegativity
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine
public import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.D.DimensionMapsAndProjectiveTransport
public import P.PrimeCoordinates.P.PerturbedProjectiveTripleExtensions
public import P.CoordinateModels.P.PairedLevelFunctionOrder
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange
public import P.CoordinateModels.D.DigitSplitOutsideOutputs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.DisjointWindowProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}


theorem node_value_on_initial_copy_support {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (ι : ℕ ↪ ℕ) (w : IntegralProjectivePoint) :
    (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).On2 (nodeShellPoint S 1 a (levelOneValues ι r) w) := by
  have hfix := nodeShellPoint_fixedByStabilizer S ha (StandardDigitPoints.digit_coords_nondegenerate (p := p) (ι := ι) (r := r)) w
  have hDepends : DependsOn (levelOneValues (p := p) ι r) ((initialCoordSet (p ^ (0 + 1)) ι (r + 1) : Finset CoordSlot) : Set CoordSlot) := by
    intro x y h
    funext l
    exact basis_form_dependsOn_of_mem (m := 0) (l := (l : ℕ)) (I := initialCoordSet (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact DigitPartitions.copySupport_on_iff.2 (hfix.supported_on_of_depends_on hDepends)

theorem splitPowerCoordinates {a b : ProfileFamily r} (ha : IsDecreasingTable 1 a) (hb : IsDecreasingTable 1 b) (ι : ℕ ↪ ℕ) (w : IntegralProjectivePoint) {y : W.M.F}
    (hy : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W y) :
    nodeShellPoint S 1 (a + b) (levelOneValues ι r) w ⊞₂ y = nodeShellPoint S 1 a (levelOneValues ι r) w ⊞₂ (nodeShellPoint S 1 b (levelOneValues ι r) w ⊞₂ y) := by
  have hDataZ : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate (p := p) (ι := ι) (r := r)
  have hSmulClosed : ∀ (c : ℝ≥0) (t : ProfileFamily r), IsDecreasingTable 1 t → IsDecreasingTable 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : ProfileFamily r, IsDecreasingTable 1 c ∧ z = nodeShellPoint S 1 c (levelOneValues ι r) w}
  have hK : IsBoxCone K := by
    refine ⟨⟨0 • a, hSmulClosed 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [windowTerm_smul S ha 0 hDataZ w, MetricCone.zero_smul2]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, hSmulClosed c t ht, (windowTerm_smul S ht c hDataZ w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have hAddBound : IsDecreasingTable 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨hFirst, ⟨B', hB'⟩, hTLe, hFour⟩ := ht' i
        refine ⟨fun m => (h1 m).add (hFirst m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (hTLe m μ)
        · simp only [Pi.add_apply, h4 m hm, hFour m hm, add_zero]
      exact ⟨t + t', hAddBound, (nodeShellPoint_add S ht ht' hDataZ w).symm⟩
  have hN : ∀ x ∈ K, InFixedPolar x ∧ (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).On2 x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨nodeShellPoint_inFixedPolar S ht hDataZ w, node_value_on_initial_copy_support S ht ι w⟩
  have h0 : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W (0 : W.M.F) := (SignedDigitExpansion.isCone_and_isClosed_adapted _).1.zero
  have h := (subcone_adapted_product_formulas hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [box_zero, zero_box] at h
  rw [nodeShellPoint_add S ha hb hDataZ w, h]

theorem affine_profile_add (f f' g g' : ℝ → ℝ≥0) :
    hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (f + f')) (ZeroEstimates.Cone.prefixProfile 1 (g + g')) =
      hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 f) (ZeroEstimates.Cone.prefixProfile 1 g) + hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 f') (ZeroEstimates.Cone.prefixProfile 1 g') := by
  funext i j μ
  simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem bounded_measurable_profile_combination {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : IsDecreasingTable 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 f) (ZeroEstimates.Cone.prefixProfile 1 g)) := by
  obtain ⟨hfBound, hBf⟩ := hfb
  obtain ⟨hgBound, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * hfBound + hgBound, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [hLimitLeft, ZeroEstimates.Cone.prefixProfile, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [hLimitLeft, ZeroEstimates.Cone.prefixProfile, hm']

omit [Fact p.Prime] in
theorem affine_profile_order (ω c : ℕ → ℝ → ℝ≥0) : isModuliDominated p (hLimitLeft r ω c) := by
  intro i j μ _
  simp only [hLimitLeft, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem window_sum_measurable_bounded {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • indicatorWeight (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • indicatorWeight (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (indicatorWeight (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, indicatorWeight (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • indicatorWeight (U k)) = fun μ => ∑ k ∈ T, (a k • indicatorWeight (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem window_sum_zero_on_omitted_set {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • indicatorWeight (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have hNotMem : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [indicatorWeight, Set.indicator_of_notMem hNotMem]

def constantWindowProfile (r : ℕ) (U : Set ℝ) : ProfileFamily r := fun _ => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)

omit [W.IsDense] in
theorem constant_window_profile_decreasing (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable 1 (constantWindowProfile r U) := fun _ =>
  ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem constant_window_profile_eq_block {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ admissibleWindow p)
    (hWithin4 : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) :
    ZeroEstimates.Cone.coneSum2 S 1 (constantWindowProfile r U) (levelOneValues ι r) = S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  rw [AuxiliaryTheory.CoordinateModels.LowBlockEstimates.low_eq_diagonal, S.finiteBlockFiltration_diagonal hWithin4.pf (fun _ => le_rfl)]
  simp only [ZeroEstimates.Cone.coneSum2, Scheme2.diagonalGeneratorSum]
  refine finsetBoxSum_congr fun α _ => ?_
  have hc : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq (p := p) hUI 1
  have hf : (fun ω => levelOneValues ι r ω α) = coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p 0) (α : ℕ)) := by
    funext ω
    simp only [levelOneValues, NatPrimes.unit_generator_basis_vector]
  rw [hf]
  simp [ZeroEstimates.layeredDigitSum, ZeroEstimates.Cone.prefixProfile, hc, constantWindowProfile]

omit [W.IsDense] [Fact p.Prime] in
theorem affine_window_profile_decomposition (U : Set ℝ) (δ σ : ℝ≥0) :
    affineRampTable r U δ σ = δ • descendingProfileFamily r 1 (indicatorWeight U) + (σ - δ * (r : ℝ≥0) / 2) • constantWindowProfile r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [affineRampTable, descendingProfileFamily, constantWindowProfile, ZeroEstimates.Cone.prefixProfile, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [affineRampTable, descendingProfileFamily, constantWindowProfile, ZeroEstimates.Cone.prefixProfile, hj]

theorem affine_window_node_decomposition (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    (hWithin4 : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : IntegralProjectivePoint) :
    nodeShellPoint S 1 (affineRampTable r U δ σ) (levelOneValues ι r) w =
      δ • nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  have hU := StandardDigitPoints.decreasing_profiles_descending_family (r := r) hW hUo hUI
  have hK := constant_window_profile_decreasing (r := r) hW hUo hUI
  have hDataZ : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate
  have hDeltaBound : IsDecreasingTable 1 (δ • descendingProfileFamily r 1 (indicatorWeight U)) := fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ (hU i)
  have hSigmaBound : IsDecreasingTable 1 ((σ - δ * (r : ℝ≥0) / 2) • constantWindowProfile r U) := fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ (hK i)
  rw [affine_window_profile_decomposition, nodeShellPoint_add S hDeltaBound hSigmaBound hDataZ, windowTerm_smul S hU _ hDataZ, windowTerm_smul S hK _ hDataZ,
    nodeShellPoint_of_constant_rows S hK (fun _ => rfl) hDataZ, constant_window_profile_eq_block S hUI hWithin4]

theorem affine_window_profile_decreasing (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (δ σ : ℝ≥0) :
    IsDecreasingTable 1 (affineRampTable r U δ σ) := by
  rw [affine_window_profile_decomposition]
  intro i
  have hU := StandardDigitPoints.decreasing_profiles_descending_family (r := r) hW hUo hUI i
  have hK := constant_window_profile_decreasing (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact ZeroEstimates.TorusWeights.isDecreasingProfile_add3 (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ hU) (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ hK)

omit [Fact p.Prime] in
theorem window_weight_le_prime {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (μ : ℝ) : (indicatorWeight U μ : ℝ) ≤ p := by
  unfold indicatorWeight
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem window_weight_eq_zero_of_not_mem {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) {μ : ℝ} (h : μ ∉ admissibleWindow p) : indicatorWeight U μ = 0 := by
  unfold indicatorWeight
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem window_weight_sq_integrable {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) :
    Integrable (fun μ => (indicatorWeight U μ : ℝ) ^ 2) (logMeasure p) := by
  have : IsFiniteMeasure (logMeasure p) := CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2
  have hm : Measurable (fun μ => (indicatorWeight U μ : ℝ) ^ 2) := by
    unfold indicatorWeight
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (window_weight_le_prime hUI μ) 2

theorem affine_coefficient_eq_rho {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * ProjectiveLineShells.rho2 r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [ProjectiveLineShells.rho2, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem affine_window_self_pairing {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    tableGram p 1 (affineRampTable r U δ σ) (affineRampTable r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * ProjectiveLineShells.rho2 r i + σ) ^ 2 * ∫ μ in admissibleWindow p, (indicatorWeight U μ : ℝ) ^ 2 ∂logMeasure p := by
  unfold tableGram
  refine Finset.sum_congr rfl fun i _ => ?_
  have hProjEq : ZeroEstimates.cut2 p (affineRampTable r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • indicatorWeight U := by
    funext μ
    unfold ZeroEstimates.cut2 affineRampTable ZeroEstimates.Cone.prefixProfile
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ admissibleWindow p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [window_weight_eq_zero_of_not_mem hUI hμ]
  simp only [ZeroEstimates.Cone.blockMinGram, Finset.sum_range_one]
  rw [hProjEq]
  unfold logInner
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [window_weight_eq_zero_of_not_mem hUI hμ]),
    ← affine_coefficient_eq_rho h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem limit_density_half_rank_le_sum (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    limitDensity N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := limitDensity_le_sum N a
  calc limitDensity N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem limit_density_zero (N : Finset (OnePoint (ZMod p))) : limitDensity N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((limitDensity_le_sum N _).trans (by simp)) zero_le

theorem disjoint_window_sq_sum_eq {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight N (fun v => ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k))) 0 μ : ℝ) *
        ProjectiveLineShells.rho2 r i + ∑ v ∈ N, (((ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))) 0 μ : ℝ) +
          r * ((ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((limitDensity N (fun v => a v k) : ℝ) * ProjectiveLineShells.rho2 r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (indicatorWeight (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [ZeroEstimates.Cone.scaledNormalizedWeight, ZeroEstimates.Cone.prefixProfile, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨kIdx, hIdx⟩ := h
    have hg : ∀ k, indicatorWeight (U k) μ = if k = kIdx then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold indicatorWeight
        rw [Set.indicator_of_mem hIdx]
      · unfold indicatorWeight
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' hIdx) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v kIdx * μ.toNNReal / μ.toNNReal) = fun v => a v kIdx := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single kIdx (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ kIdx) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v kIdx : ℝ) * μ.toNNReal + r * ((a v kIdx : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v kIdx : ℝ) + r * (a v kIdx : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, indicatorWeight (U k) μ = 0 := fun k => by
      unfold indicatorWeight
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, limit_density_zero, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem sum_window_self_pairings_le_bound {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, tableGram p 1 (affineRampTable r (U k) (limitDensity N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (affineRampTable r (U k) (limitDensity N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k)))
        (fun v => ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))) 0 := by
  classical
  have hMeasurable : MeasurableSet (admissibleWindow p) := ZeroEstimates.Cone.measurableSet_admissibleWindow
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (indicatorWeight (U k) μ : ℝ) ^ 2) ((logMeasure p).restrict (admissibleWindow p)) :=
    fun k c => ((window_weight_sq_integrable (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun hMeasurable (fun μ hμ => disjoint_window_sq_sum_eq U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [affine_window_self_pairing (hU k).2 (limit_density_half_rank_le_sum N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end ZetaTheory.DisjointWindowProfiles
