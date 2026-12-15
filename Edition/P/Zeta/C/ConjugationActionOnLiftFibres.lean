/- Reading edition
Defines simultaneous conjugation of prime and Galois element in a tower, proves it is an
involutive equivalence, and shows it preserves the sizes of fibres above conjugate
Frobenius pairs.
-/

module

public import P.Zeta.T.TowerRestrictionOfFrobeniusPairs

@[expose] public section

namespace ZetaTheory.LocalFactors.TowerLift

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace GaloisPrimes

theorem galois_smul_algebraMap_fixed (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def conjAction4 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem conjAction_inv_left (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    conjAction4 τ⁻¹ (conjAction4 τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem conjAction_inv_right (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    conjAction4 τ (conjAction4 τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def idealGaloisPairEquiv (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := conjAction4 τ
  invFun := conjAction4 τ⁻¹
  left_inv := conjAction_inv_left τ
  right_inv := conjAction_inv_right τ

theorem conjAction_mem_liftFiber [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ frobPairFiber M v j y) :
    conjAction4 τ x ∈ frobPairFiber M v j (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, galois_smul_algebraMap_fixed, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), restrictGaloisHom L (τ * x.2 * τ⁻¹)) =
      (restrictGaloisHom L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, restrictGaloisHom L τ * restrictGaloisHom L x.2 * (restrictGaloisHom L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ restrictGaloisHom L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, algebraMap_restrictNormal_smul2]
    · change restrictGaloisHom L (τ * x.2 * τ⁻¹) = restrictGaloisHom L τ * restrictGaloisHom L x.2 * (restrictGaloisHom L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end GaloisPrimes

open GaloisPrimes in
theorem ncard_liftFiber_conj [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (frobPairFiber M v j (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹)).ncard =
      (frobPairFiber M v j y).ncard := by
  have hS : frobPairFiber M v j y =
      idealGaloisPairEquiv τ ⁻¹' frobPairFiber M v j (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact conjAction_mem_liftFiber τ hx
    · intro hx
      have hx' : conjAction4 τ x ∈ frobPairFiber M v j (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹) := hx
      have h := conjAction_mem_liftFiber τ⁻¹ hx'
      have hy : ((restrictGaloisHom L τ⁻¹ • (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹).1,
          restrictGaloisHom L τ⁻¹ * (restrictGaloisHom L τ • y.1, restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹).2 * (restrictGaloisHom L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (restrictGaloisHom L τ) y.1) ?_
        change (restrictGaloisHom L τ)⁻¹ * (restrictGaloisHom L τ * y.2 * (restrictGaloisHom L τ)⁻¹) * (restrictGaloisHom L τ)⁻¹⁻¹ = y.2
        group
      rw [conjAction_inv_left, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (idealGaloisPairEquiv τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end ZetaTheory.LocalFactors.TowerLift
