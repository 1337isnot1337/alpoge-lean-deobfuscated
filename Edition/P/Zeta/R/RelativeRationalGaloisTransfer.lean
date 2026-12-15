/- Reading edition
Converts relative Galois automorphisms into rational ones fixing the base field and back,
checks compatible actions on integers, and equates fixing-subgroup cardinality with field
degree.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors.GaloisTowerTools

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finite_frobenius_pairs2 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (frobeniusPrimePairs (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem finite_primes_above5 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v hVEq
    exact ⟨v.isPrime, ⟨hVEq.symm⟩⟩

theorem conj_mem2 [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ frobeniusPrimePairs (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      frobeniusPrimePairs (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def toRationalGal (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem toRationalGal_mem_fixing (h : Gal(M/K)) : toRationalGal h ∈ fixingSubgroup3 K M := fun x => h.commutes x

theorem toRelativeGal_toRationalGal (h : Gal(M/K)) : toRelativeGal ⟨toRationalGal h, toRationalGal_mem_fixing h⟩ = h := by
  ext; rfl

theorem toRationalGal_toRelativeGal (g : fixingSubgroup3 K M) : toRationalGal (toRelativeGal g) = g := by
  ext; rfl

theorem toRationalGal_smul (h : Gal(M/K)) (y : 𝓞 M) : toRationalGal h • y = h • y :=
  RingOfIntegers.ext rfl

theorem toRelativeGal_smul (g : fixingSubgroup3 K M) (y : 𝓞 M) : toRelativeGal g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem card_fixingSubgroup_eq_finrank2 [IsGalois K M] : Nat.card (fixingSubgroup3 K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective toRelativeGal ⟨fun a b hab => ?_, fun h =>
    ⟨⟨toRationalGal h, toRationalGal_mem_fixing h⟩, toRelativeGal_toRationalGal h⟩⟩)
  apply Subtype.ext
  rw [← toRationalGal_toRelativeGal a, ← toRationalGal_toRelativeGal b, hab]

theorem algebraMap_ringOfIntegers_comp :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem card_quot_eq_absNorm (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem two_le_place_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end ZetaTheory.LocalFactors.GaloisTowerTools
