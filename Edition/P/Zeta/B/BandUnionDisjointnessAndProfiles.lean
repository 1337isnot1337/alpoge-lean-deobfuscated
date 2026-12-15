/- Reading edition
Proves pairwise disjointness and measurability of grid bands and their indexed unions,
then deduces the grid-bounded profile property for admissible functions on a local cover
structure.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.BandProfile
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem band_disjoint_of_lt (g : ExtendedGridPoint) {i j : ℕ} (hij : i < j) : Disjoint (g.schemeTensor i) (g.schemeTensor j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.etaPos.le)
  have := mul_le_mul_of_nonneg_left e g.betaPos.le
  linarith

private theorem band_disjoint_of_ne (g : ExtendedGridPoint) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.schemeTensor i) (g.schemeTensor j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact band_disjoint_of_lt g h
  · exact (band_disjoint_of_lt g h).symm

private theorem mem_bandUnion_iff_mem_indices (E : ZeroDensityData2 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.schemeTensor i) :
    μ ∈ E.bandSet j ↔ i ∈ E.gradedFamily j := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (band_disjoint_of_ne E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem band_indices_eq_of_mem (E : ZeroDensityData2 L) {t j j' : ℕ} (h : t ∈ E.gradedFamily j) (h' : t ∈ E.gradedFamily j') :
    j = j' := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.hFiberCondition
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem bandUnion_eq_of_mem (E : ZeroDensityData2 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j)
    (h' : μ ∈ E.bandSet j') : j = j' := by
  have h0 := h
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact band_indices_eq_of_mem E ht ((mem_bandUnion_iff_mem_indices E hμt).mp h')

private theorem measurableSet_bandUnion (E : ZeroDensityData2 L) (j : ℕ) : MeasurableSet (E.bandSet j) := by
  simp only [ZeroDensityData2.bandSet]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [ExtendedGridPoint.schemeTensor]
    exact measurableSet_Ioc

theorem boundedProfile_on_of_admissible (E : ZeroDensityData2 L) {m r : ℕ} {f : ZeroDensityData2.DepthProfile L} (h : E.ImportedChain m r f) : GaloisWeightFamily.On2 E.g m (E.weightLevelSet f) := by
  obtain ⟨F, ⟨-, -, hle⟩, hFamilyEq⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => hFamilyEq ▸ hle r le_rfl τ j
  intro τ
  have hTermLeOne : ∀ k μ, E.weightLevelSet f τ k μ ≤ 1 := by
    intro k μ
    simp only [ZeroDensityData2.weightLevelSet]
    by_cases hex : ∃ j ∈ Finset.range E.index7, μ ∈ E.bandSet j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ hIndexNe
        have hμ' : μ ∉ E.bandSet j' := fun h' => hIndexNe (bandUnion_eq_of_mem E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, hTermLeOne⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    hTermLeOne⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.index7,
      (if k < f τ j then (E.bandSet j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (measurableSet_bandUnion E j)
    · exact measurable_const
  · simp only [ZeroDensityData2.weightLevelSet]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [ZeroDensityData2.weightLevelSet, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [ZeroDensityData2.weightLevelSet]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.bandSet j ↔ μ' ∈ E.bandSet j :=
      (mem_bandUnion_iff_mem_indices E hμ).trans (mem_bandUnion_iff_mem_indices E hμ').symm
    by_cases hj : μ ∈ E.bandSet j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [ZeroDensityData2.weightLevelSet]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hMuNotMem : μ ∉ E.bandSet j := by
      intro hMuMem
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion₂] at hMuMem
      obtain ⟨t, ht, hμt⟩ := hMuMem
      have hIndexLt : j < E.index7 := Finset.mem_range.mp hj
      have hTimeLtK : t < E.g.K := by
        simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.index7 * E.N₁ := Nat.mul_le_mul_right _ hIndexLt
        have h4 := E.primeField
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t hTimeLtK hμt
    simp [Set.indicator_of_notMem hMuNotMem]

end ZetaTheory.BandProfile

end
