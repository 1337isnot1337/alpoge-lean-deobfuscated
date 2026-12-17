/- Reading edition
For `S : ∀ p : Place2 L, ImportedHeightTransferSite h c p`, `h.IsRat y R B`, and `0 < δ`,
`exists_basic_perturbation` gives `y'` with `h.isFiniteBasic y'`, `GridBounded y' δ (R + 2 * δ)`,
`h.integratedScore y' ≤ h.integratedScore y`, `dist y' y ≤ 2 * δ`, `|y'.mean2| ≤ 2 * δ`, and
`norm2 (fixedProj y') ≤ norm2 (fixedProj y) + 2 * δ`. It also bounds `ν.weightedLocalRemainder y'`
for every `ν : ZeroMassChoice S`. `norm_proj_add_le` proves `norm2 (fixedProj (y ⊞₂ z)) ≤ norm2
(fixedProj y) + norm2 (fixedProj z)`. Warning: `hVariance` states the distance bound `dist y' y ≤
2 * δ`, not a variance bound.
-/

module

public import P.Zeta.Z.ZeroMassChoiceSubadditivity
import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
import P.ZeroEstimates.C.CenteredBusemannDefectBounds
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ImportedHeightTransferSite.exists_basic_perturbation {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.isFiniteBasic y' ∧ GridBounded y' δ (R + 2 * δ) ∧ h.integratedScore y' ≤ h.integratedScore y ∧ dist y' y ≤ 2 * δ ∧
      |y'.mean2| ≤ 2 * δ ∧ norm2 (fixedProj y') ≤ norm2 (fixedProj y) + 2 * δ ∧
      ∀ ν : ZeroMassChoice S, ν.weightedLocalRemainder y' ≤ ν.weightedLocalRemainder y +
        4 * δ * (doubleLowerThreshold S ν.supp + ∑ p ∈ ν.supp, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by
  have hy' : h.IsRat y R (h.integratedScore y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hStruct, hMAux, hHtBound, hVariance, hAbsMeanLe⟩ := ZeroEstimates.Field.Discretization.discretize hy' hδ le_rfl
  have hm := ZeroEstimates.Field.Discretization.mass_eq_one h.toExt
  have hy0 : y.mean2 = 0 := hy.mean
  have hyc : y.center2 = y := ZeroEstimates.centered_of_first_moment_zero hy0
  have hdc : dist w.center2 y ≤ 2 * δ := by
    have e := Filtration2.dist_truncation_le hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, hStruct, ⟨hMAux.1, hMAux.2.1, hMAux.2.2⟩, hHtBound, hVariance, hAbsMeanLe, ?_, ?_⟩
  · have e := EquivariantPartitions.norm_global_proj_le_add_dist w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) ImportedChain.o) := by
      intro p _
      have ho := (S p).abs_off_sub_le w.center2 y (Filtration2.degree_truncation hm w) hy0
      rw [← (S p).off_eq_off_centered w] at ho
      have hb := ZeroEstimates.abs_pairing_sub_le_dist_left (S p).stageFactor (Filtration2.degree_truncation hm w) hy0 (ν.volume3 p)
      have hbc : (S p).b w.center2 (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).stageFactor.busemann_smul_shift 1 (-w.mean2) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.center2 (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.center2 y * dist (ν.n p) ImportedChain.o at hb
      rw [hbc] at hb
      have hlen := (S p).residue_count_nonneg
      have hDistNonneg : 0 ≤ dist (ν.n p) ImportedChain.o := dist_nonneg
      have e1 : dist w.center2 y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.center2 y * dist (ν.n p) ImportedChain.o ≤ 2 * δ * dist (ν.n p) ImportedChain.o :=
        mul_le_mul_of_nonneg_right hdc hDistNonneg
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have hDeltaDistNonneg : 0 ≤ δ * dist (ν.n p) ImportedChain.o := mul_nonneg hδ.le hDistNonneg
      nlinarith
    have hwt : ∀ p : Place2 L, 0 ≤ h.logPrimeWeight p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) ImportedChain.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) ImportedChain.o)) =
        ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.logPrimeWeight p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [ZeroMassChoice.weightedLocalRemainder, doubleLowerThreshold]
    nlinarith [hs, hsplit, hHtBound]

theorem LocalExpansionData.norm_proj_add_le (h : LocalExpansionData L) (y z : h.W.M.F) : norm2 (fixedProj (y ⊞₂ z)) ≤ norm2 (fixedProj y) + norm2 (fixedProj z) := by
  obtain ⟨hNzY, -, hdy⟩ := h.polar_part_decomposition y
  obtain ⟨hNz, -, hdz⟩ := h.polar_part_decomposition z
  have hN : InFixedPolar (h.adjustFiltration y ⊞₂ h.adjustFiltration z) := h.polar_weighted_box.2.1 _ _ hNzY hNz
  have hp0 : fixedProj (h.adjustFiltration y ⊞₂ h.adjustFiltration z) = 0 := (PrimeCoordinates.fixed_polar_iff_fixed_proj_eq_zero _).1 hN
  calc norm2 (fixedProj (y ⊞₂ z)) ≤ norm2 (fixedProj (h.adjustFiltration y ⊞₂ h.adjustFiltration z)) + dist (y ⊞₂ z) (h.adjustFiltration y ⊞₂ h.adjustFiltration z) :=
        EquivariantPartitions.norm_global_proj_le_add_dist _ _
    _ = dist (y ⊞₂ z) (h.adjustFiltration y ⊞₂ h.adjustFiltration z) := by rw [hp0]; simp [norm2]
    _ ≤ dist y (h.adjustFiltration y) + dist z (h.adjustFiltration z) := dist_box_eq_of_compatible _ _ _ _
    _ = norm2 (fixedProj y) + norm2 (fixedProj z) := by rw [dist_comm y, hdy, dist_comm z, hdz]

end ZetaTheory
