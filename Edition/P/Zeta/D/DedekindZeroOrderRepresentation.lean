/- Reading edition
P.M66740 · When does one Galois representation encode Artin and Dedekind zeta vanishing orders?

In namespace ZetaTheory (w920300, project-zeros), dedekindZeroOrderRealization (w507275, source
lines 15–30) states that for every Galois extension of number fields K, L : Type and every point
s₀ : ℂ with s₀ ≠ 1, there exist a finite-dimensional complex vector space W : Type and a
representation τ : Representation ℂ (L ≃ₐ[K] L) W (which may depend on K, L, and s₀) satisfying
two universal order-matching conditions:

1. Artin L-functions (source lines 20–26). For every finite-dimensional V : Type, every
   ρ : Representation ℂ (L ≃ₐ[K] L) V, every family of local factors P satisfying
   IsEulerFactor2 ρ v (P v) (w969198, from P.M58662) at all finite places v, and every entire
   f : ℂ → ℂ with HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
   (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants) for all s : ℂ with 1 < s.re,
     analyticOrderAt f s₀ = Module.finrank ℂ (ρ.linHom τ).invariants
   (as elements of ℕ∞, so in particular the order is finite).
2. Dedekind zeta functions (source lines 27–30). For every M : IntermediateField K L and every
   entire Z : ℂ → ℂ satisfying Z s = (s - 1) * dedekindZeta M s for all s : ℂ with 1 < s.re,
     analyticOrderAt Z s₀ =
       Module.finrank ℂ (Representation.invariants (τ.comp M.fixingSubgroup.subtype)).

Here Z is the entire extension of (s - 1) * dedekindZeta M s from Re s > 1, not the completed
Dedekind zeta function (no gamma or discriminant factors appear). Both clauses quantify over
already-given P, f, and Z rather than asserting their existence, and the hypothesis s₀ ≠ 1 is
explicitly included (though P.M94670 discards it when proving this proposition).

Small cases. Taking V = 0 gives P v z = 1 and f = 1, matching analyticOrderAt 1 s₀ = 0 =
finrank (ρ.linHom τ).invariants. For K = L = ℚ, Gal(ℚ/ℚ) is trivial and M = ⊤ gives
Z s = (s - 1) * ζ(s) for Re s > 1, so dim_ℂ W equals analyticOrderAt Z s₀ (0 at s₀ = 2 since
Z 2 = ζ(2) ≠ 0, and 1 at s₀ = -2 where ζ has a simple zero while -2 - 1 ≠ 0).

Imported directly only by P.M94670 (and referenced transitively by P.M35230 via P.M94670; outside
all 56 entry trees).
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
