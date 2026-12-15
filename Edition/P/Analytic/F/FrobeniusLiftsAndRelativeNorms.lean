/- Reading edition
Shows the Frobenius character product is multiplicative on prime powers, computes relative
norms of primes via inertia degree, and finds Galois elements realizing character values
and cyclotomic action for unramified coprime ideals.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative
import P.Analytic.F.FrobeniusUnderTowersAndRootsOfUnity
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.F.FrobeniusAtUnramifiedPrimes

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem frobeniusCharacterProduct_prime_pow2 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    frobeniusCharacterProduct K L ψ (p ^ n) = (ψ (arithmeticFrobeniusOrOne K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, frobeniusCharProd_top]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, frobeniusCharProd_mul ψ hpn hp0, ih, frobeniusCharProd_prime ψ hp hp0, pow_succ]

private theorem relNorm_maximal_eq_under_pow_inertiaDeg {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem exists_frobenius_lift_of_prime {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (hPMax4 : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (hUnramified2 : ¬ isRamifiedPrime K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), frobeniusCharacterProduct K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with hpDef
  have hPMaximal : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPMaximal (RingOfIntegers.not_isField K)
  obtain ⟨P', hPMaximal2, hPLiesOver⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have hUnderE : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have hUnderK : P'.under (𝓞 K) = p := by rw [hpDef, ← hUnderE, Ideal.under_under]
  have hInertiaEqBot2 : P'.inertia Gal(L'/K) = ⊥ := inertia_eq_bot_of_unramified hUnramified2 P' hUnderK
  have hNotExceptional : ¬ isRamifiedPrime E L' P := by
    rintro ⟨primeWitness, hWitnessMaximal, hWitnessLiesOver, hWitnessObstruction⟩
    apply hWitnessObstruction
    have := hWitnessMaximal
    have hK : primeWitness.inertia Gal(L'/K) = ⊥ :=
      inertia_eq_bot_of_unramified hUnramified2 primeWitness (by rw [hpDef, ← hWitnessLiesOver, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ primeWitness.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have hGalOverEComm : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := arithmeticFrobeniusOrOne E L' P with hgDef
  have hg : IsArithFrobAt (𝓞 E) g P' := isArithFrob_frobenius hGalOverEComm hPMax4 hNotExceptional P' hUnderE
  set F := arithmeticFrobeniusOrOne K L' p with hFDef
  have hF : IsArithFrobAt (𝓞 K) F P' := isArithFrob_frobenius hab hPMaximal hUnramified2 P' hUnderK
  have hRestrictEqFrobPow : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := frob_mul_inv_pow_mem_inertia (K := K) P' g hg F hF
    rw [hInertiaEqBot2, Subgroup.mem_bot, hUnderE, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with hUnderLEq
  have hUnderLK : P''.under (𝓞 K) = p := by rw [Ideal.under_under, hUnderK]
  have hRestrictedFrob : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    isArithFrobAt_restrictNormal P' F hF
  have hGalOverKComm : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have hInertiaEqBot : P''.inertia Gal(L/K) = ⊥ := by
    rw [Chebotarev.inertia_trivial_iff_unramified]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := Chebotarev.inertia_trivial_iff_unramified.mp hInertiaEqBot2
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have hRestrictNormal : arithmeticFrobeniusOrOne K L p = F.restrictNormal L := by
    rw [← hUnderLK]
    exact frobenius_eq_of_isArithFrob hGalOverKComm P'' hInertiaEqBot _ hRestrictedFrob
  refine ⟨g, ?_, ?_⟩
  · rw [relNorm_maximal_eq_under_pow_inertiaDeg P, frobeniusCharacterProduct_prime_pow2 ψ hPMaximal hp0, hRestrictNormal, hRestrictEqFrobPow]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have hQNotMem : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← hUnderE, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [arithFrob_smul_rootOfUnity_eq_pow g P' hg hζ hQNotMem, hUnderE]

theorem exists_frobenius_lift_of_coprime_ideal {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (hIndexJ : J ≠ ⊥)
    (hCoprime17 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (hMaxIdeals : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ isRamifiedPrime K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), frobeniusCharacterProduct K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert hIndexJ hCoprime17 hMaxIdeals
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro hIndexJ
    exact absurd Ideal.zero_eq_bot hIndexJ
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, frobeniusCharProd_top]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih hIndexJ hCoprime17 hMaxIdeals
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hPMax4 : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := hCoprime17.of_mul_left_left
    have hBCoprimeSpanQ : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := hCoprime17.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact hPMax4.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have hNotUnder : ¬ isRamifiedPrime K L' (P.under (𝓞 K)) := hMaxIdeals P hPMax4 Ideal.mul_le_left
    have hMaximalAbove : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ isRamifiedPrime K L' (R.under (𝓞 K)) :=
      fun R hR hIdealLeR => hMaxIdeals R hR (le_trans Ideal.mul_le_right hIdealLeR)
    obtain ⟨g1, h1, hGOneAux⟩ := exists_frobenius_lift_of_prime hab ψ hζ P hPMax4 hPQ hNotUnder
    obtain ⟨g2, h2, h2'⟩ := ih hB0 hBCoprimeSpanQ hMaximalAbove
    refine ⟨g1 * g2, ?_, ?_⟩
    · have hRelNormNeBot : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, frobeniusCharProd_mul ψ hRelNormNeBot hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', hGOneAux, map_mul, pow_mul]

end

end RayNormReciprocity

end Deduction2
