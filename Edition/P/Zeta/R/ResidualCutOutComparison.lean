/- Reading edition
Bounds by the second low digit sum the distance between the unit-weight cut-out of the
residual family at the lifted point and the upper family on the smaller modulus.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.M.ModulusChangeForApproximants
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem residual_cutOut_dist_upper_le (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hWeightsSub : w.VanishingWeights sc Q (fun m μ => a m μ - θ))
    {residualFamily : CellStableFamily w sc q (fun m μ => a m μ - θ)} {upperFamily : CellStableFamily w sc q' (fun m μ => a m μ - θ)} (hResidualFamily : CellApproximationBounds residualFamily) (hRangeAux3 : CellApproximationBounds upperFamily)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel 1 (residualFamily.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X')) (upperFamily.Y X') ≤ lowDigitSum sc 2 := by
  classical
  set P : SampleDomain → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := hIndep.1
  have hX' : Uniform2 X' := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced P hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : SampleDomain → ZMod q × ZMod q', Uniform2 X →
      Uniform2 fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ (TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv e) X hX)
  let y : StructuralData w (ZMod q × ZMod q') := residualFamily.toStructuralData.comap2 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : StructuralData w (ZMod q × ZMod q') := TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced upperFamily.toStructuralData
  have hu : FixedByFiniteCoordStabilizer ((TransferCertificate.reweight 1 Prod.snd (TransferCertificate.reweight 1 Prod.fst y)).Y P) :=
    Invariant2.fixed_by_finite_coord_stabilizer ((TransferCertificate.reweight 1 Prod.snd (TransferCertificate.reweight 1 Prod.fst y)).fix P hIndep) hloc
  have hu' : FixedByFiniteCoordStabilizer ((TransferCertificate.reweight 1 Prod.snd (TransferCertificate.reweight 1 Prod.fst y')).Y P) :=
    Invariant2.fixed_by_finite_coord_stabilizer ((TransferCertificate.reweight 1 Prod.snd (TransferCertificate.reweight 1 Prod.fst y')).fix P hIndep) hloc
  have hsplit := TransferCertificate.regularize_Y_eq_of_split (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P hIndep hI (x := 0) (x' := upperFamily.Y X')
    (TransferCertificate.zero_fixedByStabilizer2 _) (upperFamily.fix X' hX') TransferCertificate.zero_firstMoment (upperFamily.mean X' hX')
    (by rw [AuxiliaryTheory.MetricCone.zero_box]; rfl)
  have hR : cut2 w.A.toEquivariantModel 1 (upperFamily.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') = upperFamily.Y X' := hsplit
  rw [← hR]
  have hc := PrimePowerApproximation.dist_coarsen_modulus_le hq hQ hLogQBound4 hT hWeightsSub hResidualFamily hRangeAux3 hIndep
  calc _ ≤ dist (residualFamily.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂
          (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X')
        (upperFamily.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') :=
        dist_weight_cut_le hu hu' 1
    _ ≤ dist (residualFamily.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z)
        (upperFamily.Y X' ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z) := EquivariantPartitions.dist_box_le_left _ _ _
    _ ≤ lowDigitSum sc 2 := by simpa only [one_smul] using hc

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
