/- Reading edition
Studies the norm map on units of a completed tensor product and expresses norm sums as
Galois orbit products. It then computes the local norm subgroup index in a cyclic
extension as the degree divided by the number of primes above.
-/

import Mathlib
import P.Analytic.L.LocalHerbrandQuotientOfUnits
import P.Analytic.G.GaloisInvariantsOfTensorExtension
import P.Analytic.C.CyclicHilbertNinetyTensor

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction2.RayNormReciprocity.CyclicCohomology

private lemma arithmeticActionUnits_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : arithmeticActionUnits K M F 1 u = u :=
  Units.ext (by change act2 K M F 1 (u : F ⊗[K] M) = u; exact arithmetic_action_one2 _)

private lemma toAdditiveEnd_pow_apply2 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((toAdditiveEnd (arithmeticActionUnits K M F σ)) ^ i) x = Additive.ofMul (arithmeticActionUnits K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, arithmeticActionUnits_one]; rfl
  | succ i ih =>
    rw [pow_succ' (toAdditiveEnd (arithmeticActionUnits K M F σ)) i, pow_succ' σ i, arithmeticActionUnits_mul_apply]
    change (toAdditiveEnd (arithmeticActionUnits K M F σ)) (((toAdditiveEnd (arithmeticActionUnits K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma addMonoidEnd_finset_sum_apply {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma normSumEnd_eq_prod_galois {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    normSumEnd (toAdditiveEnd (arithmeticActionUnits K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, arithmeticActionUnits K M F (σ ^ i) u) := by
  rw [normSumEnd, addMonoidEnd_finset_sum_apply]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [toAdditiveEnd_pow_apply2]
  rfl

private lemma prod_galois_pow_eq_normFromZero {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), act2 K M F (σ ^ i) x = norm2 K M F x := by
  classical
  rw [norm2, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma normFromZero_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : norm2 K M F 1 = 1 := by
  simp only [norm2, map_one, Finset.prod_const_one]

private lemma normFromZero_mul2 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    norm2 K M F (x * y) = norm2 K M F x * norm2 K M F y := by
  simp [norm2, map_mul, Finset.prod_mul_distrib]

private lemma mem_localTensorNormSubgroup_iff {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ localTensorNormSubgroup K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        norm2 K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, normFromZero_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, normFromZero_mul2, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : norm2 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← normFromZero_mul2, Units.inv_mul, normFromZero_one]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = norm2 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = norm2 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem localTensorNormSubgroup_index_eq (hcyc : IsCyclic Gal(M/K)) :
    (localTensorNormSubgroup K M v).index = Module.finrank K M / primesAboveCount K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have hOrder : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := herbrand_localUnits_eq (v := v) σ hσ
  have hm1 : Nat.card (oddTateCohomology (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (normSumEnd (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change normSumEnd (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [normSumEnd_eq_prod_galois] at hx'
    have hProdEq : ∏ i ∈ Finset.range (orderOf σ), act2 K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := hilbert90_cyclic_tensor σ hσ x.toMul hProdEq
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (arithmeticActionUnits K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / arithmeticActionUnits K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (arithmetic_action_algebra_map σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : arithmeticActionUnits K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : act2 K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have hGalFixed : ∀ τ : Gal(M/K),
        act2 K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [arithmetic_action_pow]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := fixed_mem_range_algebraMap _ hGalFixed
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((normSumEnd (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)).ker).comap π =
        (localTensorNormSubgroup K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ localTensorNormSubgroup K M v
    rw [mem_localTensorNormSubgroup_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : normSumEnd (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [normSumEnd_eq_prod_galois] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← prod_galois_pow_eq_normFromZero σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (normSumEnd_eq_prod_galois σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← prod_galois_pow_eq_normFromZero σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), arithmeticActionUnits K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (FixedPointsModNorm (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (localTensorNormSubgroup K M v).index := by
    change ((normSumEnd (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [herbrandQuotient, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (FixedPointsModNorm (toAdditiveEnd (arithmeticActionUnits K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / primesAboveCount K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, hOrder]

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
