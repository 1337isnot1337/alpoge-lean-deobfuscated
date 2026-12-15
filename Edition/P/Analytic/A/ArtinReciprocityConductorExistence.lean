/- Reading edition
Assuming analytic continuation and the two ray norm index bounds, shows an injective
Galois character admits a conductor below which the Frobenius character product is trivial
exactly on the trivial ray class.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.A.ArtinKernelRayNormCharacterization
import P.Analytic.F.FrobeniusGeneratesCyclicGaloisGroup
import P.Analytic.F.FrobeniusGeneratorPowersViaDensity
import P.Analytic.F.FrobeniusPowerRayRelation

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem rayNormRelation_pow_of_card_dvd {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < rayNormQuotientCard K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : rayNormQuotientCard K L m ∣ k) : rayNormRelation K L m (q ^ k) ⊤ := by
  have hfin : Finite (ResidueRing.RayNormQuotient K L m) :=
    Nat.finite_of_card_ne_zero (by rw [ResidueRing.card_rayNormQuotient_eq_index]; omega)
  have := ResidueRing.isCancelMul_rayNormQuotient K L m
  let s : ResidueRing.coprimeNonzeroIdeals K m := ⟨q, hq⟩
  have hfo : ∀ y : ResidueRing.RayNormQuotient K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have hUnitsCardEqRayCard : Nat.card (ResidueRing.RayNormQuotient K L m)ˣ = rayNormQuotientCard K L m := by
    rw [← ResidueRing.card_rayNormQuotient_eq_index K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : ResidueRing.RayNormQuotient K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((ResidueRing.rayNormCon K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((ResidueRing.rayNormCon K L m).mk' s)).unit ^ rayNormQuotientCard K L m = 1 := by
      rw [← hUnitsCardEqRayCard]
      exact pow_card_eq_one'
    have h2 : ((ResidueRing.rayNormCon K L m).mk' s) ^ rayNormQuotientCard K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (ResidueRing.rayNormCon K L m).mk' (s ^ k) = (ResidueRing.rayNormCon K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : rayNormRelation K L m (s ^ k).1 (1 : ResidueRing.coprimeNonzeroIdeals K m).1 :=
    (Con.eq (ResidueRing.rayNormCon K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem frobChar_eq_one_iff_rayTrivial (hH : heckeAnalyticContinuation) (h₁ : cyclicRayNormLowerBound)
    (h₂ : rayNormUpperBound) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ isRamifiedPrime K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (frobeniusCharacterProduct K L ψ I = 1 ↔ rayNormRelation K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := isCyclic_of_injective_complexCharacter ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm hModulusCondition
  have hidx : rayNormQuotientCard K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm hModulusCondition)
  have hModulusLeMaximal : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K L p → m ≤ p :=
    fun p hp hr => hModulusCondition.trans ((hsupp p hp).2 hr)
  have hsurj := closure_unramified_frobenius_eq_top h₁ hc m hm
  refine character_one_iff_rayNorm_of_backward ψ hψ hm hModulusLeMaximal hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have hOrderEqFinrank : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, hqAux7, -, u, hu, hfq⟩ := exists_unramified_prime_frobenius_power hab g hm
  have hgen : orderOf (arithmeticFrobeniusOrOne K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, hOrderEqFinrank]
  have hMaximalNeBot : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, arithmeticFrobeniusOrOne K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (arithmeticFrobeniusOrOne K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (arithmeticFrobeniusOrOne K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have hCoprimeIdealProperty : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, rayNormRelation K L m I (q₀ ^ k) ∧
        frobeniusCharacterProduct K L ψ I = ((ψ (arithmeticFrobeniusOrOne K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact ResidueRing.rayNormRelation_refl _
      · rw [frobeniusCharProd_top, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨hFactorCoprime, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, hkNe2, hkSpec2⟩ := ih ha0 ham
      have hPMaximal : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (arithmeticFrobeniusOrOne K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact ResidueRing.rayNormRelation_mul (rayRel_of_frobenius_eq_pow hH h₁ h₂ ψ hψ m hm hModulusLeMaximal hidx
          hPMaximal hq₀ hFactorCoprime hqAux7 hgen b hb.symm) hkNe2
      · rw [frobeniusCharProd_mul ψ hp0 ha0, frobeniusCharProd_prime ψ hPMaximal hp0, hkSpec2, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, hkNe2, hkSpec2⟩ := hCoprimeIdealProperty I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (arithmeticFrobeniusOrOne K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hkSpec2, h1, Units.val_one]
  have hpos : 0 < rayNormQuotientCard K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact ResidueRing.rayNormRelation_trans hkNe2 (rayNormRelation_pow_of_card_dvd hpos ⟨hMaximalNeBot q₀ hq₀, hqAux7⟩ (hidx ▸ hdvd))

end

end RayNormReciprocity

end Deduction2
