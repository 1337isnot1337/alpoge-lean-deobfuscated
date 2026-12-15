/- Reading edition
Defines a height constant from trace model degree bounds and proves orbit growth theta
height estimates, together with computability of the constants, under admissible levels
and matrix height bounds.
-/

import P.Periods.D.DenseOrbitThetaHeightTransfer
import P.Periods.D.DenseOrbitThetaLengthBounds

namespace PeriodLatticeRealization

open HeightFunctions

def traceModelHeightConstant (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (thetaLowerLengthBound e C g N (traceModelDegreeBound g k N d) + 1) * traceModelDegreeBound g k N d

def OrbitGrowthThetaHeightBounds : Prop :=
  (∀ e C, (EliminationBound e C → ∀ g k N n, AdmissibleUniformizationLevel g N →
      ThetaHeightFromOrbitGrowth g k N n (denseOrbitThetaHeightConstant e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => denseOrbitThetaHeightConstant e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, AdmissibleUniformizationLevel g N → (∀ t ≤ traceModelDegreeBound g k N d, MatrixHeightBound t (e t) (C t)) →
      ThetaHeightFromOrbitGrowth g k N d (traceModelHeightConstant e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => traceModelHeightConstant e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem orbit_growth_theta_height_bounds : OrbitGrowthThetaHeightBounds := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => theta_bound_of_weighted_tangent h level k n, fun he hC =>
    computable_dense_orbit_constant he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => theta_bound_of_dense_orbit_estimate level fun _ _ L _ _ _ _ o η deg _ hDegBound _ =>
      ((computable_theta_length_bounds e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial hDegBound,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => traceModelDegreeBound x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold traceModelDegreeBound
    fun_prop
  exact Computable2.tailComplementSum.mul (Computable2.tailComplementSum.add (computable_lower_length_bound (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end PeriodLatticeRealization
