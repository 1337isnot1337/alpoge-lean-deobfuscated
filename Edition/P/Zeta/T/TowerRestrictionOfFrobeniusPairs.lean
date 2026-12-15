/- Reading edition
Defines restriction of prime-Galois pairs and Frobenius pair fibers along a field tower,
proving equivariance of normal restriction on rings of integers and compatibility with
Frobenius pair membership.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors.TowerLift

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev restrictGaloisHom [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem algebraMap_restrictNormal_smul2 [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (restrictGaloisHom L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((restrictGaloisHom L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def restrictPair [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), restrictGaloisHom L x.2)

variable (M) in
def frobPairFiber [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ frobeniusPrimePairs (L := M) v j ∧ restrictPair L x = y}

theorem restrictPair_mem_frob_pairs [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ frobeniusPrimePairs (L := M) v j) :
    restrictPair L x ∈ frobeniusPrimePairs (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [restrictPair, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [restrictPair, Ideal.mem_comap, map_sub, map_pow, algebraMap_restrictNormal_smul2]
    exact h3 _

end

end ZetaTheory.LocalFactors.TowerLift
