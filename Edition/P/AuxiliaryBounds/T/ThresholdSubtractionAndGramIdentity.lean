/- Reading edition
Subtracts a constant threshold from decreasing weight profiles, shows the cut profiles
remain admissible, and identifies the resulting Gram products and layered digit sums with
their subtracted versions.
-/

module
public import P.AuxiliaryBounds.C.ConeMomentBounds
public import P.AuxiliaryBounds.C.CoordinatePairCorrectionModel
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.AuxiliaryBounds.L.LimitPairNormAndTargetBounds
public import P.AuxiliaryBounds.B.BoxSumControlledApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Threshold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem isDecreasingProfile_sub (ha : IsDecreasingProfile n a) (θ : ℝ≥0) : IsDecreasingProfile n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hLimit⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hLimit m hm']

omit [Fact p.Prime] in
theorem cut_out_sub_const (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    ZeroEstimates.cut2 p (fun μ => γ μ - θ) = fun μ => ZeroEstimates.cut2 p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, Set.indicator, h]

theorem admissible_cut_out (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem fixed_box {Γ : Type} {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box2, hx g hg, hy g hg]

omit [W.IsDense] in
theorem gram_zero_left4 (x : W.M.F) : pairing2 (0 : W.M.F) x = 0 := by
  simp [pairing2, norm2, dist_comm]


theorem fst_factors_through_pair {j : ℕ} : determinedBy (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisPair p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem snd_factors_through_pair {j : ℕ} : determinedBy (DigitPartitions.evenBasisForm p j 1) (DigitPartitions.evenBasisPair p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem controlled_approx_pair_weighted_digit_sum {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (j + 1) a) (hc : IsDecreasingProfile (j + 1) c) :
    PrimeCoordinates.ControlledApprox (DigitPartitions.basePairPrefixSum W j)
      (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0) ⊞₂ layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1))
      (digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (a i)) (DigitPartitions.evenBasisForm p j 0) ⊞₂
        digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (c i)) (DigitPartitions.evenBasisForm p j 1)) := by
  have hStepAux5 := DigitPartitions.generalPosition_evenBasisForm (p := p) (j := j) 0
  have g1 := DigitPartitions.generalPosition_evenBasisForm (p := p) (j := j) 1
  have hPartition11 : DigitPartitions.GeneralPosition2 (DigitPartitions.pairDigitIndices p j 0 1) (DigitPartitions.evenBasisPair p j 0 1) := DigitPartitions.generalPosition_pair_evenBasisForm (by norm_num)
  have hd : Disjoint ({DigitPartitions.evenDigitIndex p j 0} : Finset CoordSlot) {DigitPartitions.evenDigitIndex p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (DigitPartitions.evenDigitIndex_inj.1 h) (by norm_num)
  have hIndepCoords : Indep (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1) := hStepAux5.linear_independent_of_cover g1 hd
  have hInputOneIndepZero : Indep (DigitPartitions.evenBasisForm p j 1) (DigitPartitions.evenBasisForm p j 0) := g1.linear_independent_of_cover hStepAux5 hd.symm
  have u0 := hStepAux5.exists_uniform_multiplier_of_lifts
  have u1 := g1.exists_uniform_multiplier_of_lifts
  obtain ⟨Ξ, hXiSpec, R⟩ := DigitPartitions.exists_shearReductionData W j 2
  have ny := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1) (admissible_cut_out ha)
  have hCModel := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1) (admissible_cut_out hc)
  have fx : Invariant2 (DigitPartitions.evenBasisForm p j 0) (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0)) := (equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion u0
  have fx' : Invariant2 (DigitPartitions.evenBasisForm p j 1) (layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1)) := (equivariant_polar_layered_digit_sum S hc).eqv.perm_apply_eq_of_fixes_torsion u1
  have hAFixed := ny.eqv.perm_apply_eq_of_fixes_torsion u0
  have hCFixed := hCModel.eqv.perm_apply_eq_of_fixes_torsion u1
  have hZeroPolarPrefix := DigitPartitions.prefixPartitionSum_inFixedPolar_fixed (W := W) u0
  have hOnePolarPrefix := DigitPartitions.prefixPartitionSum_inFixedPolar_fixed (W := W) u1
  have hZeroFixedByInputOne : Invariant2 (DigitPartitions.evenBasisForm p j 1) (0 : W.M.F) := fun g _ => action_zero g
  have n0 : PrimeCoordinates.ControlledApprox Ξ (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0))
      (digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (a i)) (DigitPartitions.evenBasisForm p j 0)) := by
    have h := cone_construction_compatible S ha u0
    unfold PrimeCoordinates.ControlledApprox at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (hPartition11.supported_on_of_depends_on (fx.mono fst_factors_through_pair))
      (hPartition11.supported_on_of_depends_on (hAFixed.mono fst_factors_through_pair)), box_comm, PrimeCoordinates.asymptotic_dist_add_indep_fixed_polar hInputOneIndepZero hOnePolarPrefix.1 hOnePolarPrefix.2 hZeroPolarPrefix.2 fx hAFixed]
    exact h
  have n1 : PrimeCoordinates.ControlledApprox Ξ (layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1))
      (digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (c i)) (DigitPartitions.evenBasisForm p j 1)) := by
    have h := cone_construction_compatible S hc u1
    unfold PrimeCoordinates.ControlledApprox at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (hPartition11.supported_on_of_depends_on (fx'.mono snd_factors_through_pair))
      (hPartition11.supported_on_of_depends_on (hCFixed.mono snd_factors_through_pair)), PrimeCoordinates.asymptotic_dist_add_indep_fixed_polar hIndepCoords hZeroPolarPrefix.1 hZeroPolarPrefix.2 hOnePolarPrefix.2 fx' hCFixed]
    exact h
  have hARestriction := R.slotCompression D _ (admissible_cut_out ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have hCRestriction := R.slotCompression D _ (admissible_cut_out hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have hCutGram : pairing2 (digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (a i)) (DigitPartitions.evenBasisForm p j 0))
      (digitWeightedSum D (j + 1) (fun i => ZeroEstimates.cut2 p (c i)) (DigitPartitions.evenBasisForm p j 1)) = 0 := by
    have h := DigitPartitions.gram_box_indep hIndepCoords (ny.outputNode _ u0) hAFixed hZeroFixedByInputOne hCFixed
    rwa [box_zero, gram_zero_left4] at h
  have hGramACZero : pairing2 (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0)) (layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1)) = 0 := by
    have h := DigitPartitions.gram_box_indep hIndepCoords ((equivariant_polar_layered_digit_sum S ha).outputNode _ u0) fx hZeroFixedByInputOne fx'
    rwa [box_zero, gram_zero_left4] at h
  have hn := (gram_le_and_approx_box_of_approx R.of_equiv2 hARestriction hCRestriction n0 n1).2 (by rw [hGramACZero, hCutGram])
  unfold PrimeCoordinates.ControlledApprox at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (hPartition11.supported_on_of_depends_on (fixed_box (fx.mono fst_factors_through_pair) (fx'.mono snd_factors_through_pair)))
    (hPartition11.supported_on_of_depends_on (fixed_box (hAFixed.mono fst_factors_through_pair) (hCFixed.mono snd_factors_through_pair)))] at hn
  exact hn

theorem weighted_sum_split_two_coords2 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : SampleDomain → ZMod (p ^ n)) :
    coneSum2 S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = layeredDigitSum S n a E₀ ⊞₂ layeredDigitSum S n c E₁ := by
  unfold coneSum2
  rw [DigitPartitions.finsetBoxSum_split_pair]
  rfl

theorem nondegenerate_cons_pair {E₀ E₁ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₀ E₁)) : Uniform2 fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (PrimeCoordinates.nondegenerate_fin_two_iff_pair (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem gram_sub_const_eq (ha : IsDecreasingProfile n a) (θ : ℝ≥0) :
    blockMinGram p n a (fun i μ => a i μ - θ) - θ * mass2 p n (fun i μ => a i μ - θ) =
      blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.hSevenLeP4
  obtain ⟨hfin, hm, -⟩ := D.measure_finite_support_and_mass
  unfold blockMinGram mass2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := admissible_cut_out (p := p) ha i
  have hs : isAdmissibleWeight p fun μ => ZeroEstimates.cut2 p (a i) μ - θ := hi.sub2 measurable_const
  simp only [cut_out_sub_const, weightInner, weightMass]
  rw [← D.measure_eq_log_measure hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (ZeroEstimates.cut2 p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).integrable2 (m := D.m) hm
  · simpa using (hs.integrable2 (m := D.m) hm).const_mul (θ : ℝ)

theorem cut_layeredDigitSum {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (j + 1) a) (hc : IsDecreasingProfile (j + 1) c) (θ : ℝ≥0) :
    PrimeCoordinates.cut2 W θ (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0) ⊞₂ layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1)) =
      layeredDigitSum S (j + 1) (fun i μ => a i μ - θ) (DigitPartitions.evenBasisForm p j 0) ⊞₂
        layeredDigitSum S (j + 1) (fun i μ => c i μ - θ) (DigitPartitions.evenBasisForm p j 1) := by
  have hStepAux5 := DigitPartitions.generalPosition_evenBasisForm (p := p) (j := j) 0
  have g1 := DigitPartitions.generalPosition_evenBasisForm (p := p) (j := j) 1
  have hPartition11 : DigitPartitions.GeneralPosition2 (DigitPartitions.pairDigitIndices p j 0 1) (DigitPartitions.evenBasisPair p j 0 1) := DigitPartitions.generalPosition_pair_evenBasisForm (by norm_num)
  have hInputSingletonsDisjoint : Disjoint ({DigitPartitions.evenDigitIndex p j 0} : Finset CoordSlot) {DigitPartitions.evenDigitIndex p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (DigitPartitions.evenDigitIndex_inj.1 h) (by norm_num)
  have hIndepCoords : Indep (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1) := hStepAux5.linear_independent_of_cover g1 hInputSingletonsDisjoint
  have u0 := hStepAux5.exists_uniform_multiplier_of_lifts
  have u1 := g1.exists_uniform_multiplier_of_lifts
  have hp : 3 ≤ p := le_trans (by norm_num) S.hSevenLeP4
  have ha' := isDecreasingProfile_sub ha θ
  have hc' := isDecreasingProfile_sub hc θ
  have hA : ∀ α, IsDecreasingProfile (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, IsDecreasingProfile (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := nondegenerate_cons_pair (n := j + 1) hPartition11.exists_uniform_multiplier_of_lifts
  have hu : Invariant2 (DigitPartitions.evenBasisPair p j 0 1)
      (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0) ⊞₂ layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1)) :=
    fixed_box (((equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion u0).mono fst_factors_through_pair) (((equivariant_polar_layered_digit_sum S hc).eqv.perm_apply_eq_of_fixes_torsion u1).mono snd_factors_through_pair)
  have hShiftedPairFixed : Invariant2 (DigitPartitions.evenBasisPair p j 0 1) (layeredDigitSum S (j + 1) (fun i μ => a i μ - θ) (DigitPartitions.evenBasisForm p j 0) ⊞₂
      layeredDigitSum S (j + 1) (fun i μ => c i μ - θ) (DigitPartitions.evenBasisForm p j 1)) :=
    fixed_box (((equivariant_polar_layered_digit_sum S ha').eqv.perm_apply_eq_of_fixes_torsion u0).mono fst_factors_through_pair) (((equivariant_polar_layered_digit_sum S hc').eqv.perm_apply_eq_of_fixes_torsion u1).mono snd_factors_through_pair)
  set u := layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0) ⊞₂ layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1) with huDef
  set v := layeredDigitSum S (j + 1) (fun i μ => a i μ - θ) (DigitPartitions.evenBasisForm p j 0) ⊞₂
      layeredDigitSum S (j + 1) (fun i μ => c i μ - θ) (DigitPartitions.evenBasisForm p j 1) with hvDef2
  have hShiftedPairRepr : ∀ i : ℕ, ∃ B : SignedDigitExpansion, B.Is (DigitPartitions.evenBasisPair p j 0 1) ∧ DigitPartitions.shiftedJointPartition j θ u i = u ⊞₂ θ • B.neg2 W := by
    intro i
    have hShiftedInputSpec : DigitPartitions.GeneralPosition2 (DigitPartitions.pairDigitIndices p j (2 * i + 2) (2 * i + 3)) (DigitPartitions.evenBasisPair p j (2 * i + 2) (2 * i + 3)) :=
      DigitPartitions.generalPosition_pair_evenBasisForm (by omega)
    have hd : Disjoint (DigitPartitions.pairDigitIndices p j 0 1) (DigitPartitions.pairDigitIndices p j (2 * i + 2) (2 * i + 3)) :=
      DigitPartitions.disjoint_pairDigitIndices ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (DigitPartitions.exists_expansions_of_joint (W := W) hPartition11 hShiftedInputSpec hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := stabilizer_fixed_closed_subcone (X := W.M.F) (DigitPartitions.evenBasisPair p j 0 1)
  have hCutEqShiftedProjection : ∀ i, PrimeCoordinates.cut2 W θ u = stabilizerProj (DigitPartitions.evenBasisPair p j 0 1) (DigitPartitions.shiftedJointPartition j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := hShiftedPairRepr i
    rw [hs]
    exact signedStep_eq hB hu θ
  have hCutNormSqLeGram : ∀ i, norm2 (PrimeCoordinates.cut2 W θ u) ^ 2 ≤ pairing2 (DigitPartitions.shiftedJointPartition j θ u (0 + i)) (PrimeCoordinates.cut2 W θ u) := by
    intro i
    have h : pairing2 (DigitPartitions.shiftedJointPartition j θ u (0 + i)) (stabilizerProj (DigitPartitions.evenBasisPair p j 0 1) (DigitPartitions.shiftedJointPartition j θ u (0 + i))) =
        norm2 (stabilizerProj (DigitPartitions.evenBasisPair p j 0 1) (DigitPartitions.shiftedJointPartition j θ u (0 + i))) ^ 2 :=
      (subcone_projection_estimates hK.1 hK.2 (DigitPartitions.shiftedJointPartition j θ u (0 + i))).2.1
    rw [hCutEqShiftedProjection (0 + i)]
    exact h.ge
  set ξ := digitWeightedSum D (j + 1) ((fun i => ZeroEstimates.cut2 p (a i)) - fun _ _ => θ) (DigitPartitions.evenBasisForm p j 0) ⊞₂
      digitWeightedSum D (j + 1) ((fun i => ZeroEstimates.cut2 p (c i)) - fun _ _ => θ) (DigitPartitions.evenBasisForm p j 1) with hξ
  obtain ⟨C, hC⟩ := DigitPartitions.model_integral_le_pow D hp (admissible_cut_out (p := p) ha) (admissible_cut_out (p := p) hc) θ hu
    (controlled_approx_pair_weighted_digit_sum S ha hc) hξ
  have hCutNormSqLeXiSqAdd : ∀ N : ℕ, norm2 (PrimeCoordinates.cut2 W θ u) ^ 2 ≤ norm2 ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := DigitPartitions.le_gram_frobeniusLift (u := fun i => DigitPartitions.shiftedJointPartition j θ u (0 + i)) hCutNormSqLeGram N
    have h2 := (le_abs_self _).trans
      (abs_inner_le_norm_mul_norm (prefixBarycenter (fun i => DigitPartitions.shiftedJointPartition j θ u (0 + i)) N) (PrimeCoordinates.cut2 W θ u))
    have hCutNormNonneg : 0 ≤ norm2 (PrimeCoordinates.cut2 W θ u) := dist_nonneg
    have hAverageNormNonneg : 0 ≤ norm2 (prefixBarycenter (fun i => DigitPartitions.shiftedJointPartition j θ u (0 + i)) N) := dist_nonneg
    have hb : norm2 (PrimeCoordinates.cut2 W θ u) ≤ norm2 (prefixBarycenter (fun i => DigitPartitions.shiftedJointPartition j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self hCutNormNonneg hb]
  have hle : norm2 (PrimeCoordinates.cut2 W θ u) ^ 2 ≤ norm2 ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => norm2 ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (norm2 ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact hCutNormSqLeXiSqAdd N
  have hShiftedCutA : ∀ i, isAdmissibleWeight p (((fun i => ZeroEstimates.cut2 p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (admissible_cut_out ha i).sub2 measurable_const
  have hShiftedCutC : ∀ i, isAdmissibleWeight p (((fun i => ZeroEstimates.cut2 p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (admissible_cut_out hc i).sub2 measurable_const
  have hVNormSqEq : norm2 v ^ 2 = blockMinGram p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      blockMinGram p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← inner_self, hvDef2, ← weighted_sum_split_two_coords2 S (j + 1) _ _ (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1), gram_cone_sum_eq_block_sum S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have hXiNormSqEqV : norm2 ξ ^ 2 = norm2 v ^ 2 := by
    rw [hVNormSqEq, ← inner_self, hξ, (DigitPartitions.digitWeightedSum_add_weights_box D hShiftedCutA hShiftedCutC hShiftedCutA hShiftedCutC hPartition11.exists_uniform_multiplier_of_lifts).2,
      (weighted_digit_sum_add_smul_gram (D := D) hShiftedCutA hShiftedCutA 0 u0).2.2, (weighted_digit_sum_add_smul_gram (D := D) hShiftedCutC hShiftedCutC 0 u1).2.2, D.measure_eq_log_measure hp]
    simp only [blockMinGram, weightInner, cut_out_sub_const, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := hShiftedPairRepr 0
  have htop : B.top W = partitionValue W (DigitPartitions.evenBasisPair p j 0 1) := by
    unfold SignedDigitExpansion.top partitionValue
    rw [show B.coord3 = Setoid.ker (DigitPartitions.evenBasisPair p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.neg2 W = 0 := by
    rw [box_comm]
    exact DigitPartitions.neg_box_top2 B
  have hip : pairing2 (DigitPartitions.shiftedJointPartition j θ u 0) v = pairing2 u v - θ * pairing2 (B.top W) v := by
    rw [hs]
    exact SupportedStabilizerProjections.gram_box_smul_opposite hsum (DigitPartitions.orthogonal_top_neg (DigitPartitions.on_of_fixed hB hu))
      (DigitPartitions.orthogonal_top_neg (DigitPartitions.on_of_fixed hB hShiftedPairFixed)) θ
  have huv : pairing2 u v = blockMinGram p (j + 1) a (fun i μ => a i μ - θ) + blockMinGram p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [huDef, hvDef2, ← weighted_sum_split_two_coords2 S (j + 1) a c (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1),
      ← weighted_sum_split_two_coords2 S (j + 1) _ _ (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1), gram_cone_sum_eq_block_sum S hA hA' hF, Fin.sum_univ_two]
    rfl
  have hTopGramVEq : pairing2 (B.top W) v = mass2 p (j + 1) (fun i μ => a i μ - θ) + mass2 p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, hFlatSpec⟩ :=
      S.exists_flat_subcone_orthogonal_cones (n := j + 1) (E := ![DigitPartitions.evenBasisForm p j 0, DigitPartitions.evenBasisForm p j 1]) (PrimeCoordinates.nondegenerate_fin_two_iff_pair.2 hPartition11.exists_uniform_multiplier_of_lifts)
    have hF0 : partitionValue W (DigitPartitions.evenBasisForm p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hInputOneMem : partitionValue W (DigitPartitions.evenBasisForm p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (layered_digit_sum_mem_cone S ha' (E := DigitPartitions.evenBasisForm p j 0))
    have hP1 := hmem 1 _ (layered_digit_sum_mem_cone S hc' (E := DigitPartitions.evenBasisForm p j 1))
    have hGramZeroCZero : pairing2 (partitionValue W (DigitPartitions.evenBasisForm p j 0)) (layeredDigitSum S (j + 1) (fun i μ => c i μ - θ) (DigitPartitions.evenBasisForm p j 1)) = 0 :=
      hFlatSpec 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (layered_digit_sum_mem_cone S hc')
    have hGramOneAZero : pairing2 (partitionValue W (DigitPartitions.evenBasisForm p j 1)) (layeredDigitSum S (j + 1) (fun i μ => a i μ - θ) (DigitPartitions.evenBasisForm p j 0)) = 0 :=
      hFlatSpec 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (layered_digit_sum_mem_cone S ha')
    have e1 := hfl.add _ hF0 _ hInputOneMem _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have hFlatAdd := hfl.add _ hP0 _ hP1 _ hInputOneMem
    rw [htop, show DigitPartitions.evenBasisPair p j 0 1 = pair2 (DigitPartitions.evenBasisForm p j 0) (DigitPartitions.evenBasisForm p j 1) from rfl, (partitionElement_pair_of_indep hIndepCoords).1, hvDef2,
      inner_comm (partitionValue W (DigitPartitions.evenBasisForm p j 0) ⊞₂ partitionValue W (DigitPartitions.evenBasisForm p j 1)), e1, inner_comm _ (partitionValue W (DigitPartitions.evenBasisForm p j 0)), e2,
      inner_comm _ (partitionValue W (DigitPartitions.evenBasisForm p j 1)), hFlatAdd, gram_partition_layered_sum_eq_mass S ha' u0, gram_partition_layered_sum_eq_mass S hc' u1, hGramZeroCZero, hGramOneAZero]
    ring
  have hShiftedGramEqVNormSq : pairing2 (DigitPartitions.shiftedJointPartition j θ u 0) v = norm2 v ^ 2 := by
    rw [hip, huv, hTopGramVEq, hVNormSqEq]
    have ga := gram_sub_const_eq S ha θ
    have gc := gram_sub_const_eq S hc θ
    linarith
  have hd : dist v (stabilizerProj (DigitPartitions.evenBasisPair p j 0 1) (DigitPartitions.shiftedJointPartition j θ u 0)) ^ 2 ≤
      norm2 (stabilizerProj (DigitPartitions.evenBasisPair p j 0 1) (DigitPartitions.shiftedJointPartition j θ u 0)) ^ 2 - (2 * pairing2 (DigitPartitions.shiftedJointPartition j θ u 0) v - norm2 v ^ 2) :=
    (subcone_projection_estimates hK.1 hK.2 (DigitPartitions.shiftedJointPartition j θ u 0)).2.2.2.2 v hShiftedPairFixed
  rw [← hCutEqShiftedProjection 0, hShiftedGramEqVNormSq] at hd
  have h2 : dist v (PrimeCoordinates.cut2 W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end ZeroEstimates.Cone.Threshold
