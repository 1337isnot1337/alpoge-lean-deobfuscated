/- Reading edition
Defines a proposition asserting that for Galois number field extensions a representation
exists whose fixed-subgroup invariant dimensions equal vanishing orders of completed
Dedekind zeta functions of intermediate fields at points other than one.
-/

module

public import P.Zeta.A.ArtinLFunctionStatements
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ZetaTheory

noncomputable section

open NumberField IsDedekindDomain

def dedekindZeroOrderRealization : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (s₀ : ℂ), s₀ ≠ 1 →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ (L ≃ₐ[K] L) W),
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (L ≃ₐ[K] L) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
        (∀ v, IsEulerFactor2 ρ v (P v)) → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) →
        analyticOrderAt f s₀ = Module.finrank ℂ (ρ.linHom τ).invariants) ∧
      ∀ (M : IntermediateField K L) (Z : ℂ → ℂ), Differentiable ℂ Z →
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta M s) →
        analyticOrderAt Z s₀ = Module.finrank ℂ
          (Representation.invariants (τ.comp M.fixingSubgroup.subtype))

end

end ZetaTheory
