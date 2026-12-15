/- Reading edition
Shows that distances are invariant under renaming symmetries and that evaluation distances
do not depend on the nondegenerate input. Bounds the squared distance of combined cut
families in terms of approximation errors.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.G.GeodesicInterpolationProperties
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DigitLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

namespace BoxCombination

theorem dist_renaming_smul (g : RenamingGroup) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, norm2 (g • z) ^ 2 = norm2 z ^ 2 := fun z => by
    rw [← inner_self, ← inner_self, inner_smul_smul2]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.dist_sq_eq_norm_sq_sub_inner, hn, hn, inner_smul_smul2]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem dist_eval_independent {Γ : Type} [Fintype Γ] (y y' : StructuralData w Γ) (X X' : SampleDomain → Γ) (hX : Uniform2 X) (hX' : Uniform2 X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := EventMeasure.exists_rename_of_nondegenerate hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, dist_renaming_smul]

theorem gradedFamily_ext {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem two_smul_half_smul2 (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end BoxCombination

open BoxCombination in
theorem dist_sq_add_cut_le {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ leftAlt y₂' : StructuralData w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₁) leftAlt ε)
    (h₂ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : SampleDomain → Θ × Φ} (hY : Uniform2 Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (leftAlt.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add leftAlt y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (leftAlt.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (leftAlt.Y Y) (y₂'.Y Y) with hD'
  set m : StructuralData w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : SampleDomain → Θ × Φ, m.Y X = AuxiliaryTheory.CompleteCATZeroSpace.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [MetricCone.mid_eq_half_smul_box]
    rfl
  have hApproxLeft2 : ControlledApprox m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold AuxiliaryTheory.CompleteCATZeroSpace.mid
    rw [AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry.dist_left_geodesic _ _ AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry.half_mem_Icc, dist_eval_independent y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have hApproxRight2 : ControlledApprox m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold AuxiliaryTheory.CompleteCATZeroSpace.mid
    rw [AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry.dist_geodesic_right _ _ AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry.half_mem_Icc, dist_eval_independent y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (doubleReweightAndCut 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (leftAlt.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (ControlledApprox.doubleReweightAndCut 1 Prod.fst Prod.snd hApproxLeft2 Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (ControlledApprox.doubleReweightAndCut 1 Prod.fst Prod.snd hApproxRight2 Y hY) (h₂ Y hY))
  have hDistBound := AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry.dist_mid_sq_le (leftAlt.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have hSmulTwoEq : m.smul 2 = add y₁ y₂ := gradedFamily_ext (funext fun X => two_smul_half_smul2 _)
  have hleft : (doubleReweightAndCut 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← hSmulTwoEq, hp, ← regularize_smul 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add leftAlt y₂').Y Y = (2 : ℝ≥0) • AuxiliaryTheory.CompleteCATZeroSpace.mid (leftAlt.Y Y) (y₂'.Y Y) := by
    rw [MetricCone.mid_eq_half_smul_box, two_smul_half_smul2]
    rfl
  rw [hleft, hright, MetricCone.dist_smul_smul]
  have ha0 : 0 ≤ dist p (leftAlt.Y Y) := dist_nonneg
  have hDistNonneg : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (leftAlt.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hDistSqLe : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ hDistNonneg hb 2
  have hEpsDLe : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [hDistBound, hsa, hDistSqLe, hd, hEpsDLe]

end ZetaTheory.PrimePowerApproximation.DigitLift
