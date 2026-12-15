/- Reading edition
Shows that the torus action attached to the zero grading of a torus orbit structure is
trivial for every unit and level, with a packed stage inversion lemma.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.I.IndicatorSpanAndScaledFloor

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProjectiveLineShells.TorusZeroGrading

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem zero_grading_torus_trivial (D : ℕ) (s : (PrimeFieldClosure p)ˣ) : (X.leftComponent 0).tor p D s = 1 := by
  apply Units.ext
  rw [GradingRep.tor_val, Units.val_one]
  unfold TorusOrbits.leftComponent
  rw [ofL2_calc (X.ratio_admissible 0) ((ScaledFloor.simple_scaledFloor p D).map fun i => (s : PrimeFieldClosure p) ^ i)]
  have hf : ((fun a => (s : PrimeFieldClosure p) ^ scaledFloor p D a) ∘ ratio_scalar_descends 0) = 1 := by
    funext x
    have hl : AuxiliaryTheory.CoordinateModels.ratio_scalar_descends 0 x = 0 := by
      unfold AuxiliaryTheory.CoordinateModels.ratio_scalar_descends
      exact Finsupp.sum_zero_index
    have hScaledFloorZero : AuxiliaryTheory.CoordinateModels.scaledFloor p D 0 = 0 := by
      unfold AuxiliaryTheory.CoordinateModels.scaledFloor
      simp
    simp only [Function.comp_apply, hl, hScaledFloorZero, Pi.one_apply, zpow_zero]
  rw [hf, funCalc_one]

theorem packedStages_of_primeEventual {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily (X.leftComponent k) p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => unitAction2 ((X.leftComponent k).tor p D (t i)) • y D i := by
  have hGradingAux : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.leftComponent k').commutesWithCalc (((X.leftComponent (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.leftComponent k').commutesWithCalc ((X.leftComponent (-k)).tor p D (t i)).1 := by
      rw [GradingRep.tor_val]
      exact X.gradingOf_compatible k' (-k) _
    exact hc.inv2
  have hTorAux := h.scaleParameter (u := fun D i => ((X.leftComponent (-k)).tor p D (t i))⁻¹) (hGradingAux k)
  have hzk' := (TorusOrbits.bounded_neg h).scaleParameter (u := fun D i => ((X.leftComponent (-k)).tor p D (t i))⁻¹) (hGradingAux (-k))
  have S := TorusOrbits.stable_torus_add hTorAux hzk' t
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans (S.trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
  · rw [add_neg_cancel, zero_grading_torus_trivial X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end ZetaTheory.ProjectiveLineShells.TorusZeroGrading
