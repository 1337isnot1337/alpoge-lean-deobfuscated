/- Reading edition
Combines cyclotomic Galois action arguments, commutativity of compositum Galois groups,
and finite-order facts in the ray-norm quotient to show a prime is ray-related to a power
of a generating prime.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.L.LargePrimeWithPrescribedOrderFactor
import P.Analytic.A.AdjoinRootOfUnityPreservesUnramified
import P.Analytic.A.AdjoiningPrimeRootsOfUnity
import P.Analytic.G.GaloisElementsWithPrescribedCyclotomicAction
import P.Analytic.F.FrobeniusGeneratorPowersViaDensity
import P.Analytic.F.FrobeniusPowerRayNormRelation

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma comm_of_injective_character {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := isCyclic_of_injective_complexCharacter ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma pow_smul_root_eq {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma modEq_of_primitiveRoot_pow_eq {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma pow_eq_pow_of_modEq2 {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (hModEq : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (hModEq.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma two_le_abs_norm_of_is_maximal {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma prime_not_mem_of_absNorm_lt {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := two_le_abs_norm_of_is_maximal hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma exists_smul_root_eq_pow {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma galois_comm_of_faithful_roots {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (hFixTrivial : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := exists_smul_root_eq_pow (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := exists_smul_root_eq_pow (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (hFixTrivial _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open ResidueRing in
private lemma pow_card_eq_one2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (RayNormQuotient K L m) = n)
    (hn : 0 < n) (x : RayNormQuotient K L m) : x ^ n = 1 := by
  have : Finite (RayNormQuotient K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := isCancelMul_rayNormQuotient K L m
  have hfin : ∀ y : RayNormQuotient K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (RayNormQuotient K L m)ˣ => (u : RayNormQuotient K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open ResidueRing in
private lemma rayRel_iff_class_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : coprimeNonzeroIdeals K m) :
    rayNormRelation K L m x.1 y.1 ↔ (x : RayNormQuotient K L m) = y :=
  (Con.eq (rayNormCon K L m)).symm

private lemma con_coe_pow {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem rayRel_of_frobenius_eq_pow (hH : heckeAnalyticContinuation) (h₁ : cyclicRayNormLowerBound) (h₂ : rayNormUpperBound)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hIdealLeMaximal : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K L p → m ≤ p)
    (hidx : rayNormQuotientCard K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (hCoprime16 : IsCoprime p m) (hqAux7 : IsCoprime q₀ m)
    (hgen : orderOf (arithmeticFrobeniusOrOne K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : arithmeticFrobeniusOrOne K L p = arithmeticFrobeniusOrOne K L q₀ ^ a) : rayNormRelation K L m p (q₀ ^ a) := by
  classical
  have hGalComm : ∀ a b : Gal(L/K), a * b = b * a := comm_of_injective_character ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := two_le_abs_norm_of_is_maximal hq₀
  have hFromP := two_le_abs_norm_of_is_maximal hp
  obtain ⟨Q₁, hQ₁, hQOneSpec2, hQOneNotDvd, j₁, -, hj₁⟩ := exists_large_prime_order_odd_multiple hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, hQTwoSpec2, hQTwoNotDvd, j₂, -, hj₂⟩ := exists_large_prime_order_odd_multiple hFromP hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at hQOneSpec2 hQTwoSpec2
  obtain ⟨⟨hd₁, hQZeroQOne⟩, hp₁, hQOneAux2⟩ := hQOneSpec2
  obtain ⟨⟨⟨hd₂, hQZeroQTwo⟩, hp₂, hQTwoAux4⟩, h12⟩ := hQTwoSpec2
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have hPCompareQOne := prime_not_mem_of_absNorm_lt hp hQ₁ hp₁
  have hPCompareQTwo := prime_not_mem_of_absNorm_lt hp hQ₂ hp₂
  have hQZeroCompareQOne := prime_not_mem_of_absNorm_lt hq₀ hQ₁ hQZeroQOne
  have hQZeroCompareQTwo := prime_not_mem_of_absNorm_lt hq₀ hQ₂ hQZeroQTwo
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, hFixTrivial, hZetaPairSpec⟩ :=
    exists_galois_extension_adjoin_roots_unramified (K := K) (L := L) hQ₁ hQ₂
  have hZetaAux4 := galois_comm_of_faithful_roots hGalComm hζ₁ hζ₂ hQ₁.pos hQ₂.pos hFixTrivial
  obtain ⟨g, hGProp, hg₁, hg₂⟩ := exists_galois_restrict_and_root_powers hζ₁ hζ₂ hFixTrivial hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (arithmeticFrobeniusOrOne K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => hQOneNotDvd (hQ₁.dvd_of_dvd_pow h)) hQTwoNotDvd
  have hQProdCastNeZero : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have hIdealMulNeBot : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact hQProdCastNeZero (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, hIdealQSpec, hIdealQAux, u, hu, hfq⟩ := exists_unramified_prime_frobenius_power hZetaAux4 g hIdealMulNeBot
  rw [Ideal.isCoprime_iff_sup_eq] at hIdealQSpec
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← hIdealQSpec]
    exact sup_le_sup_left Ideal.mul_le_left _
  have hDvdNotMemQ : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← hIdealQSpec]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have hQFirstNotMem : (Q₁ : 𝓞 K) ∉ q := hDvdNotMemQ (dvd_mul_right _ _)
  have hQSecondNotMem : (Q₂ : 𝓞 K) ∉ q := hDvdNotMemQ (dvd_mul_left _ _)
  have hNotQCond : ¬ isRamifiedPrime K L q := by
    intro h
    apply hq.ne_top
    have h' := hIdealLeMaximal q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, hPMax, hPLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have hPUnderEqQ : P.under (𝓞 K) = q := hPLiesOver.over.symm
  have hIsArithFrob : IsArithFrobAt (𝓞 K) (arithmeticFrobeniusOrOne K M q) P := isArithFrob_frobenius hZetaAux4 hq hIdealQAux P hPUnderEqQ
  have hPrimRootProp : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      arithmeticFrobeniusOrOne K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := arithFrob_smul_rootOfUnity_eq_pow (arithmeticFrobeniusOrOne K M q) P hIsArithFrob hζ.pow_eq_one hd
    rwa [hPUnderEqQ] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have hFrobQEqPow : arithmeticFrobeniusOrOne K L q = arithmeticFrobeniusOrOne K L q₀ ^ (a * u) := by
    have h1 := isArithFrobAt_restrictNormal (F := L) P (arithmeticFrobeniusOrOne K M q) hIsArithFrob
    have hPUnderUnderEqQ : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, hPUnderEqQ]
    have h2 := frobenius_eq_of_isArithFrob hGalComm (P.under (𝓞 L))
      (inertia_eq_bot_of_unramified hNotQCond _ hPUnderUnderEqQ) _ h1
    rw [hPUnderUnderEqQ] at h2
    rw [h2, hfq, hres, hGProp, ← pow_mul]
  have hAbsNormModEq : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← hPrimRootProp hζ₁ hQFirstNotMem, hfq, pow_smul_root_eq hg₁ u]
    rw [pow_mul]
    exact modEq_of_primitiveRoot_pow_eq hζ₁ hQ₁.pos e
  have hNormCongrQTwo : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← hPrimRootProp hζ₂ hQSecondNotMem, hfq, pow_smul_root_eq hg₂ u]
    exact modEq_of_primitiveRoot_pow_eq hζ₂ hQ₂.pos e
  have hRayNormRelQ : rayNormRelation K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, hXiProp, hf₁, hu₁⟩ :=
      exists_cyclotomic_extension_unramified (K := K) (L := L) hQ₁
    refine rayNormRelation_of_frobenius_power hH h₁ h₂ ψ hψ hQ₁ (by omega) hXiProp hf₁ hu₁ m hm hIdealLeMaximal hq hq₀ hqm
      hqAux7 hQFirstNotMem hQZeroCompareQOne (a * u) hFrobQEqPow ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hAbsNormModEq
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have hOrderFrobDvd : orderOf (arithmeticFrobeniusOrOne K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hGProp, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (arithmeticFrobeniusOrOne K L q₀ ^ a) ^ (u * u') = arithmeticFrobeniusOrOne K L q₀ ^ a := by
    have e := pow_mod_orderOf (arithmeticFrobeniusOrOne K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (arithmeticFrobeniusOrOne K L q₀ ^ a) = 1 % orderOf (arithmeticFrobeniusOrOne K L q₀ ^ a) from
      hu'.of_dvd hOrderFrobDvd, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have hFrobPEqPow : arithmeticFrobeniusOrOne K L p = arithmeticFrobeniusOrOne K L q ^ u' := by
    rw [ha, hFrobQEqPow, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← pow_smul_root_eq hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (modEq_of_primitiveRoot_pow_eq hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have hOrderDvd := orderOf_dvd_of_pow_eq_one hx
  have hAbsNormZModEq : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hNormCongrQTwo
  have hRayNormRelP : rayNormRelation K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, hXiProp2, hf₂, hu₂⟩ :=
      exists_cyclotomic_extension_unramified (K := K) (L := L) hQ₂
    refine rayNormRelation_of_frobenius_power hH h₁ h₂ ψ hψ hQ₂ (by omega) hXiProp2 hf₂ hu₂ m hm hIdealLeMaximal hp hq hCoprime16 hqm
      hPCompareQTwo hQSecondNotMem u' hFrobPEqPow ?_ ?_
    · rw [hAbsNormZModEq, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd hOrderDvd, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [hAbsNormZModEq, hFrobQEqPow]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have hOrderCoprimeU : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left hOrderDvd hu.symm
      apply hOrderCoprimeU.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (ResidueRing.RayNormQuotient K L m) = Module.finrank K L :=
    (ResidueRing.card_rayNormQuotient_eq_index K L m).trans hidx
  have hMaxCoprimeProp : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ ResidueRing.coprimeNonzeroIdeals K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : ResidueRing.coprimeNonzeroIdeals K m := ⟨q₀, hMaxCoprimeProp hq₀ hqAux7⟩
  let joinedBinomialCoordinates : ResidueRing.coprimeNonzeroIdeals K m := ⟨q, hMaxCoprimeProp hq hqm⟩
  let pElem : ResidueRing.coprimeNonzeroIdeals K m := ⟨p, hMaxCoprimeProp hp hCoprime16⟩
  have e₁ : (joinedBinomialCoordinates : ResidueRing.RayNormQuotient K L m) = (X₀ : ResidueRing.RayNormQuotient K L m) ^ (a * u) := by
    rw [← con_coe_pow]
    exact (rayRel_iff_class_eq joinedBinomialCoordinates (X₀ ^ (a * u))).1 hRayNormRelQ
  have e₂ : (pElem : ResidueRing.RayNormQuotient K L m) = (joinedBinomialCoordinates : ResidueRing.RayNormQuotient K L m) ^ u' := by
    rw [← con_coe_pow]
    exact (rayRel_iff_class_eq pElem (joinedBinomialCoordinates ^ u')).1 hRayNormRelP
  have hExponentCongr : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : ResidueRing.RayNormQuotient K L m) ^ (a * (u * u')) = (X₀ : ResidueRing.RayNormQuotient K L m) ^ a :=
    pow_eq_pow_of_modEq2 hn (pow_card_eq_one2 m hcard hn _) hExponentCongr
  have e₄ : (pElem : ResidueRing.RayNormQuotient K L m) =
      ((X₀ ^ a : ResidueRing.coprimeNonzeroIdeals K m) : ResidueRing.RayNormQuotient K L m) := by
    rw [con_coe_pow, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (rayRel_iff_class_eq pElem (X₀ ^ a)).2 e₄

end

end RayNormReciprocity

end Deduction2
