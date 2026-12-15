/- Reading edition
Shows that the mixed coordinate family remains nondegenerate when the full family of input
triples is jointly nondegenerate.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.C.ConeStabilizerProjectionAndScaleBounds
public import P.Auxiliary.U.UniformCoordinateCouplings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MixedCoordinateComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' degreeVec : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem nondegenerate_of_joint_triples (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((degreeVec k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.nondegenerate_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (liftedInputs ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, liftedInputs]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact nondeg_of_pair_nondeg h1

end ZetaTheory.MixedCoordinateComparison
