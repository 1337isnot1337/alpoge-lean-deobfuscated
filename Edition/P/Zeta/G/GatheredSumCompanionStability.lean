/- Reading edition
Proves a triangle inequality for finite box sums and bounds the distance between reflected
gathered sums whose families have upper companions agreeing outside a small measure set.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.G.GatheredSumTaggedDecomposition
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GatheredSumEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_finsetBoxSum_le_sum5 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_mapRefl_gatheredSum_of_agree : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → GaloisWeightFamily L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i))
      (X' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m (a i) (q' i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate X' →
      (∀ i, prob (fun o => E.upper_companion r (X i) o ≠ E.upper_companion r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := dist_mapRefl_gatheredSum_tagged_le (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν hMemAll hSizeAll hGood hValid hQPrimeSpec hBound hJ' hpr
  have hZPos : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have h1 := hc₀ E hE m a q X hν hMemAll hBound
  have h2 := hc₀ E hE m a q' X' hν hSizeAll hJ'
  have hU : ∀ i, Uniform2 (X i) := ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).mp hBound).1
  have hU' : ∀ i, Uniform2 (X' i) := ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X')).mp hJ').1
  have hmid : dist (coneSum Finset.univ fun i => E.restrictedGather (a i) (q i) (X i))
      (coneSum Finset.univ fun i => E.restrictedGather (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (dist_finsetBoxSum_le_sum5 _ _ _).trans ?_
    calc ∑ i, dist (E.restrictedGather (a i) (q i) (X i)) (E.restrictedGather (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            hGood i (q i) (q' i) (X i) (X' i) (hValid i) (hQPrimeSpec i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have hTNonneg : 0 ≤ t := by positivity
  have hInvPowEq : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have hInvSplit : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hZPos κ)).mpr hν
  have hCardLe : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [hInvSplit, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.hundred_le]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [hInvPowEq]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 hTNonneg
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput a q' X'))
      ≤ dist (E.S.reduce2 (E.combinedOutput a q X)) (coneSum Finset.univ fun i => E.restrictedGather (a i) (q i) (X i)) +
          dist (coneSum Finset.univ fun i => E.restrictedGather (a i) (q i) (X i))
            (coneSum Finset.univ fun i => E.restrictedGather (a i) (q' i) (X' i)) +
          dist (coneSum Finset.univ fun i => E.restrictedGather (a i) (q' i) (X' i)) (E.S.reduce2 (E.combinedOutput a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans hCardLe
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end ZetaTheory.GatheredSumEstimates

end
