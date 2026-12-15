/- Reading edition
Derives approximation for a single layer from a joint estimate with an auxiliary layer,
increasing the size bound by S³⁰ and the error by 1/S.
-/

module
public import P.AuxiliaryBounds.I.IntegerWeightedApproxDrop
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality

theorem Setup2.has_single_layer_of_joint_estimate {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {q₁ : ℕ} [NeZero q₁]
    (hConstantCase2 : SizeParams ω S 1 (fun _ : Unit => q₁)) {Z : SampleDomain → ZMod q₁} (hDataZ : Uniform2 Z) {V₂ : SampleDomain → ℤ} (hV₂ : Loc V₂)
    {f g : Nat.Primes → ℝ → ℝ≥0} (hfCondition : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)))
    (hst : HasUniformProfileBounds ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      Bounds5 (tau2 S) (Sum.elim E E') (Sum.elim (fun _ => lift2 Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (_ : Unit) => lift2 Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.HasWeightedApprox ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => lift2 Z) (fun _ => V₂)) B e) :
    w.Has2 ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hZNondegenerate : Uniform2 fun o (_ : Unit) => Z o := nondegenerate_comp_equiv hDataZ (Equiv.funUnique Unit (ZMod q₁)).symm
  have hShiftChainF : ShiftChainCondition ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) (fun _ => lift2 Z) :=
    shift_chain_of_integer_lifts hS hfCondition hConstantCase2 (X := fun _ => Z) hZNondegenerate
  have hIntegerLiftLoc : Loc (lift2 Z) := hDataZ.1.of_determined fun ω ω' e => by simp [lift2, e]
  have hShiftChainSum : ShiftChainCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => lift2 Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact hIntegerLiftLoc
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by nlinarith [hreg.2.1, hreg.1, pow_pos (by linarith [hreg.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg hShiftChainSum hShiftChainF hind (by linarith) (by linarith)
  exact Setup2.has_of_integer_lift_approx hfCondition (X := fun _ => Z) hZNondegenerate h1

end ZeroEstimates
