/- Reading edition
Bounds the squared norm of a single row by its profile self-pairing plus T⁻¹ and the norm
of a transferred family sum by its cardinality times ZT.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GatheredProfileGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ExistenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_from_zero_box_le2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h1 := MetricCone.normOf_box_sq x y
  have h2 := (abs_le.mp (MetricCone.abs_inner_le_norm_mul_norm x y)).2
  have hx := MetricCone.normOf_nonneg x
  have hy := MetricCone.normOf_nonneg y
  have hxy := MetricCone.normOf_nonneg (x ⊞₂ y)
  nlinarith

theorem norm_from_zero_finset_box_sum_le2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ν : Type} [Fintype ν]
    (u : ν → X) : norm2 (coneSum Finset.univ u) ≤ ∑ i, norm2 (u i) := by
  classical
  have key : ∀ l : List ν, norm2 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => norm2 (u i)).sum := by
    intro l
    induction l with
    | nil => simp [MetricCone.normOf_zero]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (norm_from_zero_box_le2 _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold coneSum
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem norm_rows_sq_le_self_pairing_add : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      norm2 (E.restrictedGather a q X) ^ 2 ≤ totalCrossEnergy m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have hShiftChainA : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hF.1, hF.2.1, E.g, E.width_params_exist, E.hAdmit, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.depth6 := hE.1
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) (by omega) hShiftChainA hShiftChainA hF.2.2.2.2 hX
  rw [MetricCone.inner_self] at h1
  have hUpperBound := (abs_le.mp h1).2
  have hTransformEq6 : norm2 (E.restrictedGather a q X) = norm2 (E.ℛ.evalOrZero a q X) := by
    show norm2 (E.S.res.restrictValue _) = _
    unfold ZeroEstimates.Field.ReductionData6.restrictValue
    exact (Filtration2.inner_le_map_and_norm_map _ _ _ _ 0).2
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hETSqLeInvT : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT5 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have hELeInvTCube : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right hELeInvTCube (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have hTNeZero : E.sc.T ≠ 0 := hTPos.ne'
          field_simp
  rw [hTransformEq6]
  linarith

theorem norm_transfer_gather_sum_le_card_mul : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (coords3 : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (∀ i, E.SizeParams m (b i) (q i)) → E.jointlyNondegenerate coords3 →
      norm2 (E.S.reduce2 (E.combinedOutput b q coords3)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := ZetaTheory.ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ coords3 hF hX
  have hU : ∀ i, Uniform2 (coords3 i) := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff.mp hX).1
  have hZNonneg : 0 ≤ E.Z := by linarith [E.hundred_le]
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right hZNonneg hOneLeT5
  have hi : ∀ i, norm2 (E.ℛ.evalOrZero (b i) (q i) (coords3 i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) hZNonneg two_ne_zero).mp
      (hc E hE m (q i) (b i) (coords3 i) (hF i) (hU i))) hZT
  have hTransformEq6 : norm2 (E.S.reduce2 (E.combinedOutput b q coords3)) = norm2 (E.combinedOutput b q coords3) := by
    show norm2 (E.S.res.restrictValue _) = _
    unfold ZeroEstimates.Field.ReductionData6.restrictValue
    exact (Filtration2.inner_le_map_and_norm_map _ _ _ _ 0).2
  rw [hTransformEq6]
  calc norm2 (E.combinedOutput b q coords3) ≤ ∑ i, norm2 (E.ℛ.evalOrZero (b i) (q i) (coords3 i)) := norm_from_zero_finset_box_sum_le2 _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
