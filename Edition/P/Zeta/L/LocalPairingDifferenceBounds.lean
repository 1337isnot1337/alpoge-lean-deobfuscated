/- Reading edition
Bounds the pairing of a shell filtration with another filtration by a difference of local
pairings at a finite node, and analogously at the point at infinity.
-/

module
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.L.ListSumsOfRestrictedTables

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

theorem local_pairing_difference_lower_bound (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsTruncatedAntitone n y) (hgy : isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U)) {η : FrobeniusProjectiveFiltration p W.M} (hη : IsShellFiltration S n U Z v y η)
    {w : FrobeniusProjectiveFiltration p W.M} (hw : w.HasFiniteDegree2) {z₀ : W.M.F}
    (hz₀ : pairing2 z₀ (finiteShellPoint S n (windowProfileFamily2 y U) Z v) ≤ pairing2 (ProjectiveFiltration.constantLift _ z₀) η) :
    pairing2 η w ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (z₀ ⊞₂ finiteShellPoint S n (windowProfileFamily2 y U) Z v) w -
      ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) z₀ w := by
  have hT : IsDecreasingTable n (windowProfileFamily2 y U) := RenamingEquivariance.isDecreasingTable_restrict hy hU.measurableSet hUI
  have hNormSq11 : norm2 (finiteShellPoint S n (windowProfileFamily2 y U) Z v) ^ 2 = tableGram p n (windowProfileFamily2 y U) (windowProfileFamily2 y U) := by
    rw [← gram_nodeShellPoint_same S hT hT hDataZ (some v)]
    show _ = pairing2 (finiteShellPoint S n (windowProfileFamily2 y U) Z v) (finiteShellPoint S n (windowProfileFamily2 y U) Z v)
    unfold pairing2
    rw [dist_self]
    ring
  have hN : norm2 (finiteShellPoint S n (windowProfileFamily2 y U) Z v) = norm2 η := by
    have e : norm2 (finiteShellPoint S n (windowProfileFamily2 y U) Z v) ^ 2 = norm2 η ^ 2 := hNormSq11.trans hη.norm_sq_eq_weighted_step_sum.symm
    have h0 : 0 ≤ norm2 (finiteShellPoint S n (windowProfileFamily2 y U) Z v) := dist_nonneg
    have hZero10 : 0 ≤ norm2 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have hMeasurable2 : ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (finiteShellPoint S n (windowProfileFamily2 y U) Z v) η + pairing2 (ProjectiveFiltration.constantLift _ z₀) η ≤
      ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (z₀ ⊞₂ finiteShellPoint S n (windowProfileFamily2 y U) Z v) η := by
    rw [box_comm z₀]
    exact ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := IntegralProjectivePoint.point2 p (some v)) (z := finiteShellPoint S n (windowProfileFamily2 y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have hPairingLe2 : ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) z₀ η ≤ pairing2 z₀ (finiteShellPoint S n (windowProfileFamily2 y U) Z v) := by
    have := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := η) (s := IntegralProjectivePoint.point2 p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : norm2 η * norm2 η ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (z₀ ⊞₂ finiteShellPoint S n (windowProfileFamily2 y U) Z v) η -
      ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) z₀ η := by
    have := hη.norm_sq_eq_weighted_step_sum
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ finiteShellPoint S n (windowProfileFamily2 y U) Z v) = norm2 η := by rw [dist_self_box, hN]
  have hHeadEstimate := ProjectiveFiltration.local_pairing_difference_lower_bound (ξ := η) (η := w) (s := IntegralProjectivePoint.point2 p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ finiteShellPoint S n (windowProfileFamily2 y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at hHeadEstimate
  rcases (dist_nonneg : 0 ≤ norm2 η).lt_or_eq with hpos | hZeroTerm
  · exact le_of_mul_le_mul_left hHeadEstimate hpos
  · have hEtaZero : η = 0 := dist_eq_zero.1 hZeroTerm.symm
    have hScalarCondition : finiteShellPoint S n (windowProfileFamily2 y U) Z v = 0 := dist_eq_zero.1 (hN.trans hZeroTerm.symm)
    rw [hEtaZero, hScalarCondition, box_zero, sub_self]
    simp [pairing2, norm2, dist_comm]

theorem local_pairing_diff_lower_bound_infty (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsTruncatedAntitone n y) (hfy : isModuliDominated p (windowProfileFamily2 y U)) (hgy : isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U)) {η : FrobeniusProjectiveFiltration p W.M}
    (hη : IsShellFiltration S n U Z v y η) {w : FrobeniusProjectiveFiltration p W.M} (hw : w.HasFiniteDegree2) {z₀ : W.M.F}
    (hz₀ : pairing2 z₀ (infinityShellPoint S n (windowProfileFamily2 y U) Z) ≤ pairing2 (ProjectiveFiltration.constantLift _ z₀) η) :
    pairing2 η w ≤ ProjectiveFiltration.localPairing OnePoint.infty (z₀ ⊞₂ infinityShellPoint S n (windowProfileFamily2 y U) Z) w - ProjectiveFiltration.localPairing OnePoint.infty z₀ w := by
  have hT : IsDecreasingTable n (windowProfileFamily2 y U) := RenamingEquivariance.isDecreasingTable_restrict hy hU.measurableSet hUI
  have hNormSq11 : norm2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) ^ 2 = tableGram p n (windowProfileFamily2 y U) (windowProfileFamily2 y U) := by
    rw [← gram_nodeShellPoint_same S hT hT hDataZ none]
    show _ = pairing2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) (infinityShellPoint S n (windowProfileFamily2 y U) Z)
    unfold pairing2
    rw [dist_self]
    ring
  have hN : norm2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) = norm2 η := by
    have e : norm2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) ^ 2 = norm2 η ^ 2 := hNormSq11.trans hη.norm_sq_eq_weighted_step_sum.symm
    have h0 : 0 ≤ norm2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) := dist_nonneg
    have hZero10 : 0 ≤ norm2 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have hMeasurable2 : ProjectiveFiltration.localPairing (OnePoint.infty) (infinityShellPoint S n (windowProfileFamily2 y U) Z) η + pairing2 (ProjectiveFiltration.constantLift _ z₀) η ≤
      ProjectiveFiltration.localPairing (OnePoint.infty) (z₀ ⊞₂ infinityShellPoint S n (windowProfileFamily2 y U) Z) η := by
    rw [box_comm z₀]
    exact ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := OnePoint.infty) (z := infinityShellPoint S n (windowProfileFamily2 y U) Z) (z' := z₀)
  have hcon := hη.hLocalRelation hfy y hy hfy hgy
  have hInftyEq : η.eval2 OnePoint.infty = infinityShellPoint S n (windowProfileFamily2 y U) Z := by
    have h1 := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := η) (s := OnePoint.infty) (z := infinityShellPoint S n (windowProfileFamily2 y U) Z)
    have h2 := ProjectiveFiltration.normFromZero_genericFiber (ξ := η) (s := OnePoint.infty)
    have hip : pairing2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) (η.eval2 OnePoint.infty) = (norm2 (infinityShellPoint S n (windowProfileFamily2 y U) Z) ^ 2 +
        norm2 (η.eval2 OnePoint.infty) ^ 2 - dist (infinityShellPoint S n (windowProfileFamily2 y U) Z) (η.eval2 OnePoint.infty) ^ 2) / 2 := rfl
    have hDistSqLe : dist (infinityShellPoint S n (windowProfileFamily2 y U) Z) (η.eval2 OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.norm_sq_eq_weighted_step_sum
      rw [h2] at hip
      nlinarith
    have hd : dist (infinityShellPoint S n (windowProfileFamily2 y U) Z) (η.eval2 OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm hDistSqLe (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have hPairingLe2 : ProjectiveFiltration.localPairing (OnePoint.infty) z₀ η ≤ pairing2 z₀ (infinityShellPoint S n (windowProfileFamily2 y U) Z) := by
    have := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [hInftyEq] at this
  have hΔ : norm2 η * norm2 η ≤ ProjectiveFiltration.localPairing (OnePoint.infty) (z₀ ⊞₂ infinityShellPoint S n (windowProfileFamily2 y U) Z) η -
      ProjectiveFiltration.localPairing (OnePoint.infty) z₀ η := by
    have := hη.norm_sq_eq_weighted_step_sum
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ infinityShellPoint S n (windowProfileFamily2 y U) Z) = norm2 η := by rw [dist_self_box, hN]
  have hHeadEstimate := ProjectiveFiltration.local_pairing_difference_lower_bound (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ infinityShellPoint S n (windowProfileFamily2 y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at hHeadEstimate
  rcases (dist_nonneg : 0 ≤ norm2 η).lt_or_eq with hpos | hZeroTerm
  · exact le_of_mul_le_mul_left hHeadEstimate hpos
  · have hEtaZero : η = 0 := dist_eq_zero.1 hZeroTerm.symm
    have hScalarCondition : infinityShellPoint S n (windowProfileFamily2 y U) Z = 0 := dist_eq_zero.1 (hN.trans hZeroTerm.symm)
    rw [hEtaZero, hScalarCondition, box_zero, sub_self]
    simp [pairing2, norm2, dist_comm]

end ZetaTheory.ProjectiveLineShells
