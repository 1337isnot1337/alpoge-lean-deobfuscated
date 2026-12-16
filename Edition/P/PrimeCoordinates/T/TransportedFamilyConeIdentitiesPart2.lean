/- Reading edition
Proves integrability and squared-distance formulas for admissible weights in transported
families. Shows the transported map preserves cone geometry, and establishes orthogonality
and box additivity relations among generator images.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCompatibilityExistencePart3

public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamiliesPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace NatPrimes LinearCombinations

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

section NumericalBounds2

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem isAdmissibleWeight.integrable2 (hγ : isAdmissibleWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem isAdmissibleWeight.integral_sub_sq_eq (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, isAdmissibleWeight p δ → isAdmissibleWeight p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using isAdmissibleWeight.integrable2 hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end NumericalBounds2

namespace TransportedFamily

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
  (hγ' : isAdmissibleWeight p γ')

theorem embed_base_eq_zero {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [MetricCone.zero_smul2] using B.F_smul_weight (isAdmissibleWeight.const 1) 0 hd

include hγ hγ'

theorem dist_sq_F_eq_integral {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_F_F_same hγ hγ hd, B.gram_F_F_same hγ' hγ' hd, B.gram_F_F_same hγ hγ' hd,
    isAdmissibleWeight.integral_sub_sq_eq B.measure_compl_support_eq_zero hγ hγ']

end TransportedFamily

theorem LinearCombinations.linearIndependent_shear_pair (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : CoordSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem TransportedFamily.comparison_of_pointwise_bound {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
    (hγ' : isAdmissibleWeight p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : CoordSpace p := Finsupp.single 0 1
  set b : CoordSpace p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.sub2 hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.F_add_weight hγ hδ e1]
    exact B.F_congr_ae hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.measure_compl_support_eq_zero).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : IsAdmissibleForm p (coordForm2 p 1 - coordForm2 p 0) :=
    ⟨fun h0 => by simpa [e, coordForm2] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.exists_common_cancellation_set ![a + b, b]
    ![coordForm2 p 0, coordForm2 p 1 - coordForm2 p 0] (fun α => by fin_cases α <;> simp [admissible_coordForm, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [coordForm2, a, b]
  obtain ⟨K', f', k', -⟩ := B.exists_common_cancellation_set ![a, b]
    ![coordForm2 p 0, coordForm2 p 1] (fun α => by fin_cases α <;> simp [admissible_coordForm])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [coordForm2, a, b]
  rw [eq, ← f.box_assoc2 (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.F_add_box_eq hγ (by simpa [a, b] using linearIndependent_shear_pair (p := p) 1),
    f'.box_assoc2 (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem gram_and_box_of_orthogonal_shifts {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.Orthogonal2 n n' x) (hy : MetricCone.Orthogonal2 n n' y) (hx0 : pairing2 n x = 0)
    (hy0 : pairing2 n y = 0) (a b : ℝ≥0) :
    pairing2 (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * pairing2 n n + pairing2 x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := compatible_self_of_box_eq_zero h
  have hBoxAux := ((hn.smul a).box h hx).smul_left2 b
  refine ⟨?_, ?_⟩
  · rw [box_comm (b • n), Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h b) (hy.smul_left2 b) hBoxAux, inner_comm _ y,
      inner_comm _ (b • n), box_comm (a • n),
      Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h a) (hx.smul_left2 a) (hy.smul_left2 a),
      Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h a) (hx.smul_left2 a) ((hn.smul b).smul_left2 a)]
    simp only [inner_smul_left2, inner_smul_right2]
    rw [inner_comm y n, hy0, hx0, inner_comm y x]
    ring
  · rw [box_comm (b • n) y, ← Orthogonal2.box_assoc2 (smul_box_eq_zero h b) hBoxAux (hy.smul_left2 b), box_comm (a • n) x,
      box_comm (x ⊞₂ a • n) y, ← Orthogonal2.box_assoc2 (smul_box_eq_zero h a) (hy.smul_left2 a) (hx.smul_left2 a),
      (Orthogonal2.box_smul_add_and_cancel h (hy.box h hx) a b).1, box_comm (y ⊞₂ x), box_comm y x]

private theorem box_assoc_of_orthogonal_ray {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.Orthogonal2 n n' x) (hy : MetricCone.Orthogonal2 n n' y) (hx0 : pairing2 n x = 0)
    (hy0 : pairing2 n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [MetricCone.zero_smul2] using (gram_and_box_of_orthogonal_shifts h hx hy hx0 hy0 a 0).2

namespace GrowthActionCompatibility

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G) {g : LinearGroup p j}

def IsOrthogonalWithZeroGram (g : LinearGroup p j) (y : O.T.N.F) : Prop :=
  ∀ i, MetricCone.Orthogonal2 (O.G' (survives g i)) (O.lowerSumExcept g i) y ∧ pairing2 (O.G' (survives g i)) y = 0

omit [W.IsDense] in
theorem transfer_smul2 (c : ℝ≥0) (u : W.M.F) : O.inducedMap (c • u) = c • O.inducedMap u := O.T.transfer_smul2 c u

include h hG

section growthMatchingClosure

variable {u u' : W.M.F} (hu : u ∈ growthMatchingClosure G g) (hu' : u' ∈ growthMatchingClosure G g)

include hu hu'

theorem graphSubgroup_box : O.inducedMap (u ⊞₂ u') = O.inducedMap u ⊞₂ O.inducedMap u' := (map_preserves_cone_geometry h hG O.T hu hu').2.1

theorem graphSubgroup_gram : pairing2 (O.inducedMap u) (O.inducedMap u') = pairing2 u u' := (map_preserves_cone_geometry h hG O.T hu hu').2.2

theorem graphSubgroup_dist : dist (O.inducedMap u) (O.inducedMap u') = dist u u' := (map_preserves_cone_geometry h hG O.T hu hu').1

theorem graphSubgroup_injective (e : O.inducedMap u = O.inducedMap u') : u = u' := by
  rw [← dist_eq_zero, ← O.graphSubgroup_dist h hG hu hu', e, dist_self]

end growthMatchingClosure

omit O in
theorem gram_up_self {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    pairing2 (G.up (j + 1) L) (G.up (j + 1) L) = j * dyadicScale η := by
  rw [inner_self, LevelFunction.up, hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ))]

omit O in
theorem up_matchesGrowth_single (g : LinearGroup p j) (i : ℕ) :
    EventuallyMatchesGrowth G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (evenLinearForm (survives g i))) := by
  simpa using (single_weight_conditions h hG g i 1).2

omit O in
theorem partition_matchesGrowth_single (g : LinearGroup p j) (i : ℕ) :
    EventuallyMatchesGrowth G g (Finsupp.single i (1 : ℝ≥0)) (partitionValue W (evenLinearForm (survives g i))) := by
  simpa [weightedBoxSum, finsetBoxSum_singleton, (expansion_is_generator g i).top, level2, Real.toNNReal_of_nonpos, MetricCone.zero_smul2]
    using eventualEquality_weightedSum h hG g (Finsupp.single i 1)

theorem gram_generator_self (g : LinearGroup p j) (i : ℕ) : pairing2 (O.G' (survives g i)) (O.G' (survives g i)) = j * dyadicScale η := by
  rw [inner_self, O.norm_graph_map, ← inner_self, gram_up_self h hG (nondegenerate_transformed_basis g i)]

private theorem orthogonal_distinct_generators {g : LinearGroup p j} {k i : ℕ} (hk : k ≠ i) :
    MetricCone.Orthogonal2 (O.G' (survives g i)) (O.lowerSumExcept g i) (O.G' (survives g k)) ∧
      pairing2 (O.G' (survives g i)) (O.G' (survives g k)) = 0 := by
  obtain ⟨of_equiv2, off⟩ := O.adapted_growth_cancellation_and_gram h hG g i
  obtain ⟨offset, e⟩ := off _ ((hG.up_properties h j.le_succ).1.eqv.adapted_of_ne_basis_index g hk.symm)
  exact ⟨(of_equiv2.compatible_iff_inner_add_eq_zero _).1 offset, e⟩

theorem transported_isOrtho (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d} (hd : d ≠ 0) : O.IsOrthogonalWithZeroGram g (O.Z.F γ d) := by
  intro i
  obtain ⟨of_equiv2, -⟩ := O.adapted_growth_cancellation_and_gram h hG g i
  obtain ⟨k, e⟩ := O.lowElement_cancels_and_orthogonal h hG hγ g i hd
  have par : MetricCone.Orthogonal2 _ _ _ := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 k
  exact ⟨par, by rw [MetricCone.Orthogonal2, inner_comm _ (O.lowerSumExcept g i), e, add_zero] at par; rwa [inner_comm]⟩

theorem compatibleSet_closed (g : LinearGroup p j) : IsBoxCone {y | O.IsOrthogonalWithZeroGram g y} := by
  have of_equiv2 := O.opposite_growth_lower_sum_except h hG g
  exact ⟨fun i => ⟨compatible_zero _ _, inner_zero_right2 _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [inner_smul_right2, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (of_equiv2 i) (hy' i).1, by
      rw [Orthogonal2.inner_box_of_compatible (of_equiv2 i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem gram_two_generator_combo {y y' : O.T.N.F} (hy : O.IsOrthogonalWithZeroGram g y) (hy' : O.IsOrthogonalWithZeroGram g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (survives g 0) ⊞₂ b • O.G' (survives g 1)
    let x' := a' • O.G' (survives g 0) ⊞₂ b' • O.G' (survives g 1)
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have hSumEqZero : O.G' (survives g 0) ⊞₂ O.lowerSumExcept g 0 = 0 := O.opposite_growth_lower_sum_except h hG g 0
  have q := O.orthogonal_distinct_generators h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, pairing2 (O.G' (survives g 0)) (c • O.G' (survives g 1)) = 0 := fun c => by
    rw [inner_smul_right2, q.2, mul_zero]
  have P : ∀ c {w}, MetricCone.Orthogonal2 (O.G' (survives g 0)) (O.lowerSumExcept g 0) w → pairing2 (O.G' (survives g 0)) w = 0 →
      MetricCone.Orthogonal2 (O.G' (survives g 0)) (O.lowerSumExcept g 0) (c • O.G' (survives g 1) ⊞₂ w) ∧
        pairing2 (O.G' (survives g 0)) (c • O.G' (survives g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box hSumEqZero hw, by rw [Orthogonal2.inner_box_of_compatible hSumEqZero (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := gram_and_box_of_orthogonal_shifts hSumEqZero Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := gram_and_box_of_orthogonal_shifts (O.opposite_growth_lower_sum_except h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := gram_and_box_of_orthogonal_shifts hSumEqZero (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [box_assoc_of_orthogonal_ray hSumEqZero (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    box_assoc_of_orthogonal_ray hSumEqZero (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, inner_smul_left2, inner_smul_right2]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, smul_box_smul_same, box_assoc_of_orthogonal_ray hSumEqZero (q.1.smul _) ((hy 0).1.box hSumEqZero (hy' 0).1) (z _)
    (by rw [Orthogonal2.inner_box_of_compatible hSumEqZero (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem gram_and_box_one_generator {y y' : O.T.N.F} (hy : O.IsOrthogonalWithZeroGram g y) (hy' : O.IsOrthogonalWithZeroGram g y') (a a' : ℝ≥0) :
    pairing2 (a • O.G' (survives g 0) ⊞₂ y) (a' • O.G' (survives g 0) ⊞₂ y') = a * a' * (j * dyadicScale η) + pairing2 y y' ∧
    (a • O.G' (survives g 0) ⊞₂ y) ⊞₂ (a' • O.G' (survives g 0) ⊞₂ y') =
      (a + a') • O.G' (survives g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.gram_two_generator_combo h hG hy hy' a 0 a' 0
  simp only [MetricCone.zero_smul2, box_zero, inner_smul_left2, inner_smul_right2, smul_box_smul_same,
    O.gram_generator_self h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem box_rearrange_generators {y y' : O.T.N.F} (hy : O.IsOrthogonalWithZeroGram g y) (hy' : O.IsOrthogonalWithZeroGram g y') (a b : ℝ≥0) :
    (a • O.G' (survives g 0) ⊞₂ y) ⊞₂ (b • O.G' (survives g 1) ⊞₂ y') =
      (a • O.G' (survives g 0) ⊞₂ b • O.G' (survives g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [MetricCone.zero_smul2] using (O.gram_two_generator_combo h hG hy hy' a 0 0 b).2

end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
