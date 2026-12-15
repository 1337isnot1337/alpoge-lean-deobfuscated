/- Reading edition
Assuming analytic Hecke input and ray norm bounds, shows two ideals whose Frobenius
elements and norms modulo Q correspond by a power are ray norm related, using an auxiliary
cyclotomic extension.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormRelationEquivalence
import P.Analytic.F.FaithfulComplexCharactersOfCyclicGroups
import P.Analytic.F.FrobeniusInCompositumWithRootsOfUnity
import P.Analytic.F.FrobeniusRestrictionToFixedField
import P.Analytic.C.CyclotomicFrobeniusReciprocity
import P.Analytic.R.RayNormRelationDescent
import P.Analytic.F.FrobeniusActionOnRootsOfUnity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitiveRoot_pow_eq_iff {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma isCoprime_of_maximal_not_le {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hNonzero
  exact h (le_sup_right.trans (hP.eq_of_le hNonzero le_sup_left).ge)

private lemma mul_ne_bot {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (hIndexJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI hIndexJ ⊢
  exact mul_ne_zero hI hIndexJ

private lemma pow_ne_bot {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem rayNormRelation_of_frobenius_power (hH : heckeAnalyticContinuation) (h₁ : cyclicRayNormLowerBound) (h₂ : rayNormUpperBound)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (hTwoLtQ : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (hFixTrivial : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ isRamifiedPrime K L p →
      ¬ isRamifiedPrime K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hIdealLeMaximal : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (hYCoprime : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (hQNotMemY : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : arithmeticFrobeniusOrOne K L x = arithmeticFrobeniusOrOne K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (hOrderDvd : orderOf (arithmeticFrobeniusOrOne K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    rayNormRelation K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hQPos : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have hSmulZetaEqPow : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := hSmulZetaEqPow a
    obtain ⟨j, hj⟩ := hSmulZetaEqPow b
    refine galois_eq_of_restrict_eq_and_root_eq hζ hFixTrivial ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ isRamifiedPrime K L p := by
    intro p hp hCoprime16 hr
    have hle := hIdealLeMaximal p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at hCoprime16
    exact hp.ne_top hCoprime16
  have hxL := hnr x hx hxm
  have hyL := hnr y hy hYCoprime
  have hXUnramified := hunr x hx hxQ hxL
  have hyUnramified := hunr y hy hQNotMemY hyL
  obtain ⟨hxr, hxz⟩ := frobenius_restrict_and_cyclotomic_action hζ hFixTrivial hab hab' hx hxQ hxL hXUnramified
  obtain ⟨hyr, hyz⟩ := frobenius_restrict_and_cyclotomic_action hζ hFixTrivial hab hab' hy hQNotMemY hyL hyUnramified
  have hFrobeniusPowSmul : ∀ k : ℕ, arithmeticFrobeniusOrOne K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (arithmeticFrobeniusOrOne K L' y ^ k).restrictNormal L = arithmeticFrobeniusOrOne K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (arithmeticFrobeniusOrOne K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : arithmeticFrobeniusOrOne K L' x = arithmeticFrobeniusOrOne K L' y ^ c := by
    refine galois_eq_of_restrict_eq_and_root_eq hζ hFixTrivial ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, hFrobeniusPowSmul, primitiveRoot_pow_eq_iff hζ hQPos, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (arithmeticFrobeniusOrOne K L' y) with hHDef
  set E := IntermediateField.fixedField H with hEEq
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have hRestrictMemH : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have hRestrictScalarsPow : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have hRestrictScalarsSmul : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have hFrobXMem : arithmeticFrobeniusOrOne K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have hFrobYMem : arithmeticFrobeniusOrOne K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨primeOverX, hPx, hPxLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨primeOverY, hPyMaximal, hPyLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have hPxUnder : primeOverX.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp hPxLiesOver).symm
  have hPyUnder : primeOverY.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp hPyLiesOver).symm
  obtain ⟨hXNormEq, hXLe, hXSpec⟩ := frobenius_fixedField_restrict hab' H hx hXUnramified hFrobXMem primeOverX hPxUnder
  obtain ⟨hYNormEq, hYLe, hYSpec⟩ := frobenius_fixedField_restrict hab' H hy hyUnramified hFrobYMem primeOverY hPyUnder
  have hFrobGenerates : ∀ g : Gal(L'/E), ∃ n : ℕ, g = arithmeticFrobeniusOrOne E L' (primeOverY.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (hRestrictMemH g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [hRestrictScalarsPow, hYSpec]
    exact hn.symm
  have hZetaStabilizer : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := hFrobGenerates g
    rw [hRestrictScalarsSmul, hRestrictScalarsPow, hYSpec] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← hFrobeniusPowSmul]; exact hg
    have h3 := (primitiveRoot_pow_eq_iff hζ hQPos _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : arithmeticFrobeniusOrOne K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hOrderDvd.trans (orderOf_dvd_of_pow_eq_one h3))
    have hYMapPowEqOne : arithmeticFrobeniusOrOne K L' y ^ n = 1 := by
      refine galois_eq_of_restrict_eq_and_root_eq hζ hFixTrivial ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [hRestrictScalarsPow, hYSpec, hYMapPowEqOne]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨arithmeticFrobeniusOrOne E L' (primeOverY.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := hFrobGenerates g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨evalHom, hEvalComp⟩ := exists_injective_complexCharacter (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, hModulusSpec, hKernel⟩ :=
    frobeniusProduct_eq_one_iff_rayNormRelation hH h₁ h₂ evalHom hEvalComp hQ hTwoLtQ hζ hZetaStabilizer
  set X := primeOverX.under (𝓞 E) with hXDef9
  set Y := primeOverY.under (𝓞 E) with hYDef
  have hXMaximal : X.IsMaximal := Ideal.IsMaximal.under _ _
  have hYMaximal : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have hXNeBot : X ≠ ⊥ := fun h => hx0 (by rw [← hXNormEq, h, Ideal.relNorm_bot])
  have hYNeBot : Y ≠ ⊥ := fun h => hy0 (by rw [← hYNormEq, h, Ideal.relNorm_bot])
  have hXUnder : X.under (𝓞 K) = x := by rw [hXDef9, Ideal.under_under]; exact hPxUnder
  have hYUnder : Y.under (𝓞 K) = y := by rw [hYDef, Ideal.under_under]; exact hPyUnder
  set liftedModulus : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with hModulusDef
  have hQCastNeZero : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have hModulusNeBot : liftedModulus ≠ ⊥ := mul_ne_bot _ _ (mul_ne_bot _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have hModulusLeBase : liftedModulus ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have hModulusLeSpan : liftedModulus ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have hModulusLeMap : liftedModulus ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have hPrimeComparison2 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ isRamifiedPrime E L' P →
      IsCoprime P liftedModulus := by
    intro P p hP hp hPp hpQ hCoprime16 hPNotLeMod
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact isCoprime_of_maximal_not_le P _ hP (fun h => hPNotLeMod ((hModulusSpec P hP).mp h))
    · refine isCoprime_of_maximal_not_le P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine isCoprime_of_maximal_not_le P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at hCoprime16
      exact hp.ne_top hCoprime16
  have hXCoprime : IsCoprime X liftedModulus := hPrimeComparison2 X x hXMaximal hx hXUnder hxQ hxm hXLe
  have hYCoprime2 : IsCoprime Y liftedModulus := hPrimeComparison2 Y y hYMaximal hy hYUnder hQNotMemY hYCoprime hYLe
  have hFrobXEqPow : arithmeticFrobeniusOrOne E L' X = arithmeticFrobeniusOrOne E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [hXSpec, hRestrictScalarsPow, hYSpec, hxy])
  have hFrobYPowOrder : arithmeticFrobeniusOrOne E L' Y ^ orderOf (arithmeticFrobeniusOrOne K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [hRestrictScalarsPow, hYSpec, pow_orderOf_eq_one]; rfl)
  have hCharYPow : ∀ n : ℕ, frobeniusCharacterProduct E L' evalHom (Y ^ n) = ((evalHom (arithmeticFrobeniusOrOne E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, frobeniusCharProd_top]
    | succ n ih =>
      rw [pow_succ, frobeniusCharProd_mul evalHom (pow_ne_bot _ _ hYNeBot) hYNeBot, ih,
        frobeniusCharProd_prime evalHom hYMaximal hYNeBot, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (arithmeticFrobeniusOrOne K L' y) := orderOf_pos _
  have hOrderMulEq : c + c * (orderOf (arithmeticFrobeniusOrOne K L' y) - 1) = orderOf (arithmeticFrobeniusOrOne K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (arithmeticFrobeniusOrOne K L' y) = s + 1 := ⟨orderOf (arithmeticFrobeniusOrOne K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have hCharOnCoprime : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I liftedModulus →
      frobeniusCharacterProduct E L' evalHom I = ((evalHom (arithmeticFrobeniusOrOne E L' Y ^ c) : ℂˣ) : ℂ) →
      rayNormRelation E L' liftedModulus (I * Y ^ (c * (orderOf (arithmeticFrobeniusOrOne K L' y) - 1))) ⊤ := by
    intro I hI hIc hCharX
    refine (hKernel liftedModulus hModulusNeBot hModulusLeBase hModulusLeSpan _ (mul_ne_bot _ _ hI (pow_ne_bot _ _ hYNeBot))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left hYCoprime2))).mp ?_
    rw [frobeniusCharProd_mul evalHom hI (pow_ne_bot _ _ hYNeBot), hCharX, hCharYPow, ← Units.val_mul, ← map_mul,
      ← pow_add, hOrderMulEq, pow_mul, hFrobYPowOrder, one_pow, map_one, Units.val_one]
  have hN1 := hCharOnCoprime X hXNeBot hXCoprime (by rw [frobeniusCharProd_prime evalHom hXMaximal hXNeBot, hFrobXEqPow])
  have hN2 := hCharOnCoprime (Y ^ c) (pow_ne_bot _ _ hYNeBot) (IsCoprime.pow_left hYCoprime2) (hCharYPow c)
  have hXY : rayNormRelation E L' liftedModulus X (Y ^ c) :=
    ResidueRing.rayNormRelation_cancel_right (pow_ne_bot _ _ hYNeBot)
      (ResidueRing.rayNormRelation_trans hN1 (ResidueRing.rayNormRelation_symm hN2))
  have hfin := rayNormRelation_relNorm (K := K) (E := E) (L := L) (L' := L')
    (isComplex_of_primitive_root hTwoLtQ hζ) m hModulusLeMap hXY
  rwa [map_pow, hXNormEq, hYNormEq] at hfin

end

end RayNormReciprocity

end Deduction2
