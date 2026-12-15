/- Reading edition
Combines rationality, integral coordinate closeness, and a uniform local norm bound ν to
obtain the global norm bound ν + 3e + δ.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.S.ScaledFiltrationPlacePairingBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_le_of_integral_coordinates_close (w : Setup2 L) {ω : PrimeWeights2} (hω : w.Support2 ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, norm2 (x P) ≤ ν) : norm2 y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, hGSpec, hMassBound⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) hGSpec
  set G := ω.S.filter (fun P => dist (w.reduce2 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have hHalfLeWeightSum : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold PrimeWeights2.ForMostGoodPrimes at hMassBound
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.reduce2 P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.reduce2 P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.reduce2 P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.weightSum3
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.reduce2 P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert hMassBound using 2
    linarith
  have hGNonempty : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, hWeightedGPLe⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) hGNonempty (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨hPMemSupport, hdist, hWeightPPos⟩ : P ∈ ω.S ∧ dist (w.reduce2 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hGPLeTwiceE : g P ≤ 2 * e := le_of_mul_le_mul_left hWeightedGPLe hWeightPPos
  have hSp : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hPMemSupport)
  have hSubUnitMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
  have hSubMassEqOne : AuxiliaryTheory.mass2 ((w.A.res P).M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact (w.A.res P).mass
  have hyc : norm2 y = norm2 y.center2 := by
    have h1 := Filtration2.normOf_truncation_sq hSubUnitMassOne y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : norm2 y = norm2 (w.reduce2 P y).center2 := by
    rw [hyc, w.prime_reduction_eq_reduce_filtration hSp]
    unfold ZeroEstimates.Field.LocalExpansionData.restrictValue
    exact (ZeroEstimates.Field.IntegralModelData.norm_reduceFiltration_centered (w.res (w.primePoint P hSp)) y).symm
  have hNormLeNormAddDist : norm2 (w.reduce2 P y) ≤ norm2 (x P) + dist (w.reduce2 P y) (x P) := by
    unfold MetricCone.norm2
    linarith [dist_triangle (w.reduce2 P y) (x P) 0]
  calc norm2 y = norm2 (w.reduce2 P y).center2 := hy1
    _ ≤ norm2 (w.reduce2 P y) := Filtration2.norm_truncation_le hSubMassEqOne _
    _ ≤ norm2 (x P) + dist (w.reduce2 P y) (x P) := hNormLeNormAddDist
    _ ≤ ν + (g P + δ) := add_le_add (hx P hPMemSupport) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end ZetaTheory.GridApproximation.RenamingEquivariance
