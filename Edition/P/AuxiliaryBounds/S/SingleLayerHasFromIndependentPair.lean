/- Reading edition
Derives a single-layer approximation property from one for a two-component profile, using
independence of auxiliary reductions, at the cost of increasing the height bound by S³⁰
and error by 1/S.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Setup2.has_of_two_component_approx {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (hConstantCase2 : w.SizeParams ω S 1 (fun _ : Unit => q₁)) {Z : SampleDomain → ResidueVector w.D q₁}
    (hDataZ : Uniform2 Z) {V₂ : SampleDomain → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (hStable7 : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)))
    (hst : HasUniformProfileBounds ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      w.Bounds5 P 1 (tau2 S) (Sum.elim E E') (Sum.elim (fun _ => w.galoisIntegerLift β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (_ : Unit) => w.galoisIntegerLift β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.HasWeightedApprox ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => w.galoisIntegerLift β Z) (fun _ => V₂)) B e) :
    w.Has2 ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hUnitNondeg : Uniform2 fun o (_ : Unit) => Z o := nondegenerate_comp_equiv hDataZ (Equiv.funUnique Unit (ResidueVector w.D q₁)).symm
  have hUnitFamily : w.ShiftChainCondition ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) (fun _ => w.galoisIntegerLift β Z) :=
    ZeroEstimates.Field.Quantitative2.shift_chain_of_integer_lifts w hS hreg.2.1 hStable7 hConstantCase2 (X := fun _ => Z) hUnitNondeg
  have hLocZ : Loc (w.galoisIntegerLift β Z) := hDataZ.1.of_determined fun ω ω' e => by simp [Setup2.galoisIntegerLift, e]
  have hSumFamily : w.ShiftChainCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => w.galoisIntegerLift β Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocZ
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by
    nlinarith [hreg.1.2.1, hreg.1.1, pow_pos (by linarith [hreg.1.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg hSumFamily hUnitFamily hind (by linarith) (by linarith)
  exact Setup2.has_of_integer_lift_approx hStable7 hreg.2.1 (X := fun _ => Z) hUnitNondeg h1

end ZeroEstimates.Field.Quantitative2
