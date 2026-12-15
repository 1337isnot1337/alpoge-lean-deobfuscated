/- Reading edition
Defines the congruence unit subgroup away from finitely many primes, global integral
units, Galois actions on units and infinite places, restricted and quotient endomorphisms,
and the sum-zero integer functions on a finite set.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def unitsCongruentAwayFrom (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), localCongruenceSubgroup M Q 0

def integralUnitsSubgroup : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range

def galoisPlacePerm (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹

def galoisUnitsMap (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)

end

noncomputable def restrictedUnitsEnd {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  toAdditiveEnd ((φ.comp H.subtype).codRestrict H fun x => h x x.2)

noncomputable def quotientUnitsEnd {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  toAdditiveEnd (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))

def restrictAddEnd {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2

def sumZeroFunctions (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker

def permComposeEnd {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
