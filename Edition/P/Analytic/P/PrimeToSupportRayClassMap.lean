/- Reading edition
Defines the part of an ideal prime to a finite prime set, shows it is multiplicative,
nonzero, and coprime to the modulus, and builds a homomorphism from field units to ray
quotient units.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.P.PositivityOfRayClassCount

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def primeToPart2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem primeToPart_ne_bot_coprime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : primeSupport K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : primeToPart2 S I ≠ ⊥ ∧ IsCoprime (primeToPart2 S I) m := by
  constructor
  · intro h
    have hd : primeToPart2 S I ∣ I := by
      have h1 : primeToPart2 S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, hqCondition⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have hqNeBot : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have hqIsPrime : q.IsPrime := (Ideal.prime_iff_isPrime hqNeBot).mp hqp
    have hqIsMaximal : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hqNeBot hqIsPrime
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', hqPrimeMemFactors, hqPrimeAssociated⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at hqPrimeAssociated
      apply hqCondition
      apply hS
      unfold primeSupport
      rw [Multiset.mem_toFinset, hqPrimeAssociated]
      exact hqPrimeMemFactors
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNonzero
    exact hnot ((hqIsMaximal.eq_of_le hNonzero le_sup_left).symm ▸ le_sup_right)

private theorem primeToPart_mul (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hIndexJ : J ≠ ⊥) : primeToPart2 S (I * J) = primeToPart2 S I * primeToPart2 S J := by
  unfold primeToPart2
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem primeToPart_top (S : Finset (Ideal (𝓞 K))) : primeToPart2 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold primeToPart2
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem rayClassMk_congr (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : ResidueRing.rayClassMk (M := M) hI = ResidueRing.rayClassMk hIndexJ := by
  subst h
  rfl

private theorem isUnit_rayNormQuotient (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : ResidueRing.RayNormQuotient K M m) :
    IsUnit x := by
  have : IsCancelMul (ResidueRing.RayNormQuotient K M m) := ResidueRing.isCancelMul_rayNormQuotient K M m
  have : Finite (ResidueRing.RayNormQuotient K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [ResidueRing.card_rayNormQuotient_eq_index]
    exact (rayNormQuotientCard_pos (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : ResidueRing.RayNormQuotient K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem exists_principal_rayClass_hom (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : primeSupport K m ⊆ S) :
    ∃ Φ : Kˣ →* (ResidueRing.RayNormQuotient K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : ResidueRing.RayNormQuotient K M m) =
        ResidueRing.rayClassMk (primeToPart_ne_bot_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : ResidueRing.RayNormQuotient K M m →* (ResidueRing.RayNormQuotient K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => isUnit_rayNormQuotient m hm x)
  let c : 𝓞 K → (ResidueRing.RayNormQuotient K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (ResidueRing.rayClassMk (primeToPart_ne_bot_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← ResidueRing.rayClassMk_one (K := K) (M := M) (m := m)]
    apply rayClassMk_congr
    rw [Ideal.span_singleton_one, primeToPart_top]
  have hCMul : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← ResidueRing.rayClassMk_eq_of_rel]
    apply rayClassMk_congr
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact primeToPart_mul S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← hCMul x y' hx hy', ← hCMul x' y hx' hy, h]
  have hAlgebraMapInjective : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have hUnitXY : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply hAlgebraMapInjective
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ hAlgebraMapInjective).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ hAlgebraMapInjective).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (ResidueRing.RayNormQuotient K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [hUnitXY 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [hUnitXY (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          hCMul _ _ (hnum a) (hnum b), hCMul _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (ResidueRing.RayNormQuotient K M m)ˣ) : ResidueRing.RayNormQuotient K M m) = _
  rw [hUnitXY a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end NormIndex

end RayNormReciprocity

end Deduction2
