/- Reading edition
Restates bracket lemmas for mean-zero fixed vectors, bounding Gram pairings and distances
after adding scaled partition elements, and showing distance preservation and projection
recovery.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.HasUniformPathApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable (A : ArithmeticModel) {Γ Δ Θ : Type}

theorem gram_le_of_close_partition_sums {U : SampleDomain → Γ} {V : SampleDomain → Δ} {Z : SampleDomain → Θ} (hU : Loc U) (hV : Loc V) (hDataZ : Loc Z)
    (hUV : Indep U V) (hQuotIndep : Indep (pair2 Z U) V) {a x : A.M.F} (ha : a.mean2 = 0) (hxm : x.mean2 = 0) (hx : Invariant2 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (hOneLeE4 : 0 ≤ e') (hHeightULe : H U ≤ T) (hHeightVLe : H V ≤ T)
    (hd : dist (a ⊞₂ partitionValue A.toEquivariantModel V) (x ⊞₂ partitionValue A.toEquivariantModel V) ≤ e) (hGramLe8 : pairing2 a (partitionValue A.toEquivariantModel (pair2 U V)) ≤ e')
    (affine_height_le_projection_add_const : 0 ≤ pairing2 a (partitionValue A.toEquivariantModel U) + e') :
    pairing2 x (partitionValue A.toEquivariantModel U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact ZetaTheory.SelectedCoordinatePairs.gram_le_of_close_partition_sums A.toEquivariantModel hU hV hDataZ hUV hQuotIndep ha (polar_of_firstMoment_eq_zero hxm) hx hΛ hOneLeE4 hHeightULe hHeightVLe hd hGramLe8 affine_height_le_projection_add_const

theorem abs_gram_partition_le {c : SampleDomain → Δ} {Z : SampleDomain → Θ} (hc : Loc c) (hDataZ : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.mean2 = 0) (hx' : x'.mean2 = 0) (hfix : Invariant2 Z x') {e e' T : ℝ}
    (hHeightCLe : H c ≤ T) (hna : norm2 a ≤ 2 * Real.sqrt T) (hnx : norm2 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ partitionValue A.toEquivariantModel c) (x' ⊞₂ partitionValue A.toEquivariantModel c) ≤ e) (hn : |norm2 a ^ 2 - norm2 x' ^ 2| ≤ e') :
    |pairing2 a (partitionValue A.toEquivariantModel c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact ZetaTheory.SelectedCoordinatePairs.abs_gram_partition_le A.toEquivariantModel hc hDataZ hZc ha hx' (polar_of_firstMoment_eq_zero hx') hfix hHeightCLe hna hnx hd hn

theorem dist_add_smul_partition_sq_le {c : SampleDomain → Δ} {Z : SampleDomain → Θ} (hc : Loc c) (hDataZ : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.mean2 = 0) (hx' : x'.mean2 = 0) (hfix : Invariant2 Z x') {e e' T : ℝ}
    (hHeightCLe : H c ≤ T) (hna : norm2 a ≤ 2 * Real.sqrt T) (hnx : norm2 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ partitionValue A.toEquivariantModel c) (x' ⊞₂ partitionValue A.toEquivariantModel c) ≤ e) (hn : |norm2 a ^ 2 - norm2 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • partitionValue A.toEquivariantModel c) (x' ⊞₂ ρ • partitionValue A.toEquivariantModel c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact ZetaTheory.SelectedCoordinatePairs.dist_add_smul_partition_sq_le A.toEquivariantModel hc hDataZ hZc ha hx' (polar_of_firstMoment_eq_zero hx') hfix hHeightCLe hna hnx hd hn hρ

theorem dist_add_smul_partition_eq {X : SampleDomain → Γ} {c : SampleDomain → Δ} (hX : Loc X) (hc : Loc c) (hNondegIff : Indep X c)
    {x x' : A.M.F} (hxm : x.mean2 = 0) (hxLower5 : x'.mean2 = 0) (hx : Invariant2 X x) (hx' : Invariant2 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • partitionValue A.toEquivariantModel c) (x' ⊞₂ ρ • partitionValue A.toEquivariantModel c) = dist x x' := by
  exact ZetaTheory.SelectedCoordinatePairs.dist_add_smul_partition_eq A.toEquivariantModel hX hc hNondegIff (polar_of_firstMoment_eq_zero hxm) (polar_of_firstMoment_eq_zero hxLower5)
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hxm, hxLower5, add_zero])) hx hx' ρ

theorem proj_add_smul_partition {X : SampleDomain → Γ} {c : SampleDomain → Δ} (hX : Loc X) (hc : Loc c) (hNondegIff : Indep X c)
    {x : A.M.F} (hxm : x.mean2 = 0) (hx : Invariant2 X x) (ρ : ℝ≥0) :
    stabilizerProj X (x ⊞₂ ρ • partitionValue A.toEquivariantModel c) = x := by
  exact ZetaTheory.SelectedCoordinatePairs.proj_add_smul_partition A.toEquivariantModel hX hc hNondegIff (polar_of_firstMoment_eq_zero hxm) hx ρ

end ZetaTheory.SelectedCoordinatePairs.HasUniformPathApproximation
