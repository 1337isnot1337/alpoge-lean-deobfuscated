/- Reading edition
Shows norm from zero obeys a triangle inequality, that halved cut partition elements and
top-path threshold lifts have nonpositive norm, and that threshold lifting does not
increase the unselected factor.
-/

module

public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.N.NormAndRestrictionBasics
public import P.Zeta.R.ReweightAlgebra
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ThresholdLiftNorms

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem norm_from_zero_le_dist_add (x x' : w.A.M.F) : norm2 x ≤ dist x x' + norm2 x' := by
  rw [← PrimePowerApproximation.WideExpansionSupport.dist_zero_eq_norm2 x, ← PrimePowerApproximation.WideExpansionSupport.dist_zero_eq_norm2 x']
  exact dist_triangle _ _ _

theorem cut_half_partition_norm_nonpos {Γ : Type} [Fintype Γ] (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 (cut2 w.A.toEquivariantModel (1 / 2) ((1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X)) ≤ 0 := by
  have key := BlockIndex3.ReweightAlgebra.cut_reweight_controlled (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (topPath : StructuralData w Γ) X hX
  have e1 : (cutOutInWeight (1 / 2) (reweight (1 / 2) id (topPath : StructuralData w Γ))).Y X =
      cut2 w.A.toEquivariantModel (1 / 2) ((1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X) := by
    show cut2 w.A.toEquivariantModel (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => id (X o)) = _
    rw [AuxiliaryTheory.MetricCone.zero_box]
    rfl
  have e2 : norm2 ((reweight (1 / 2 - 1 / 2) id (topPath : StructuralData w Γ)).Y X) ≤ 0 := by
    show norm2 ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤ 0
    rw [AuxiliaryTheory.MetricCone.zero_box, tsub_self, normOf_smul]
    simp
  rw [e1] at key
  have h3 := norm_from_zero_le_dist_add (cut2 w.A.toEquivariantModel (1 / 2) ((1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X))
    ((reweight (1 / 2 - 1 / 2) id (topPath : StructuralData w Γ)).Y X)
  linarith

theorem thresholdLift_topPath_norm_nonpos (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : Uniform2 V) :
    norm2 ((PrimePowerApproximation.thresholdLift (1 / 2) q' (topPath : StructuralData w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : Uniform2 (pair2 (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨hNondegFirst, hX', hI⟩ := nondegenerate_pair_iff.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).2) with hu
  have hfix : Invariant2 (fun o => (V o).2) u := by
    have h := reweight_fix (1 / 2) id (topPath : StructuralData w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [topPath, AuxiliaryTheory.MetricCone.zero_box, id] using h
  have hUMomentZero : u.mean2 = 0 := by
    have h := reweight_mean (1 / 2) id (topPath : StructuralData w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [topPath, AuxiliaryTheory.MetricCone.zero_box, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hTopPathEval : (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily (1 / 2) q' (topPath : StructuralData w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    regularize_Y_eq_of_split 2 hinj _ V hV hI (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero _) hfix zero_firstMoment hUMomentZero rfl
  have hApproxEval : (PrimePowerApproximation.thresholdLift (1 / 2) q' (topPath : StructuralData w (∀ α, ZMod (q α)))).Y V =
      cut2 w.A.toEquivariantModel (1 / 2) ((1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ u) := by
    show cut2 w.A.toEquivariantModel (1 / 2) ((doubleReweightAndCut 2 Prod.fst Prod.snd
      (liftModulusFamily (1 / 2) q' (topPath : StructuralData w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (V o).1) = _
    rw [hTopPathEval, AuxiliaryTheory.MetricCone.zero_box, AuxiliaryTheory.MetricCone.box_comm]
  rw [hApproxEval, weight_cut_scaled_partition_box hNondegFirst hI hfix le_rfl, tsub_self]
  refine (PrimePowerApproximation.IndependentSums.norm_box_le_add _ _).trans ?_
  rw [normOf_smul]
  have := cut_half_partition_norm_nonpos (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem unselectedFactor_thresholdLift_le (y : StructuralData w (∀ α, ZMod (q α))) : familyNorm (PrimePowerApproximation.thresholdLift (1 / 2) q' y) ≤ familyNorm y := by
  by_cases hex : ∃ V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), Uniform2 V
  · obtain ⟨V, hV⟩ := hex
    have hN : ControlledApprox y (topPath : StructuralData w (∀ α, ZMod (q α))) (familyNorm y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ familyNorm y
      rw [PrimePowerApproximation.WideExpansionSupport.dist_zero_eq_norm2, unselectedFactor_eq_normFromZero y X hX]
    have hS := PrimePowerApproximation.ControlledApprox.thresholdLift (1 / 2) (q' := q') hN V hV
    rw [unselectedFactor_eq_normFromZero _ V hV]
    have h1 := norm_from_zero_le_dist_add ((PrimePowerApproximation.thresholdLift (1 / 2) q' y).Y V)
      ((PrimePowerApproximation.thresholdLift (1 / 2) q' (topPath : StructuralData w (∀ α, ZMod (q α)))).Y V)
    have h2 := thresholdLift_topPath_norm_nonpos (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : familyNorm (PrimePowerApproximation.thresholdLift (1 / 2) q' y) = 0 := by
      unfold familyNorm
      rw [dif_neg hex]
    have h1 : 0 ≤ familyNorm y := by
      unfold familyNorm
      split_ifs
      · exact normOf_nonneg _
      · exact le_rfl
    rw [h0]
    exact h1

end ZetaTheory.DefectVanishesOn.ThresholdLiftNorms
