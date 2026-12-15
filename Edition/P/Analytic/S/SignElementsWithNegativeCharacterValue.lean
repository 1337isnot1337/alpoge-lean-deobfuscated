/- Reading edition
Assuming Hecke analytic continuation and cyclic ray norm index bounds, finds a modulus
supported exactly on ramified primes. For each relevant real place it then gives a
congruent element, negative there and positive elsewhere, whose Frobenius character
product is −1.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative
import P.Analytic.F.FaithfulComplexCharactersOfCyclicGroups
import P.Analytic.L.LargePrimeWithPrescribedOrderFactor
import P.Analytic.A.AdjoinRootOfUnityPreservesUnramified
import P.Analytic.F.FrobeniusInCompositumWithRootsOfUnity
import P.Analytic.F.FrobeniusGeneratorPowersViaDensity
import P.Analytic.C.ComplexConjugationAndRootsOfUnity
import P.Analytic.P.PrescribedSignsCongruentElements
import P.Analytic.N.NormSignsAtRealPlaces
import P.Analytic.F.FrobeniusLiftsAndRelativeNorms
import P.Analytic.R.RayNormRelationDescent
import P.Analytic.N.NormOfCongruenceToOne

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitiveRoot_pow_eq_iff_zmod {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma ideal_mul_ne_bot {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (hIndexJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI hIndexJ ⊢
  exact mul_ne_zero hI hIndexJ

private lemma cyclic_involution_unique {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem exists_sign_element_character_neg_one (hH : heckeAnalyticContinuation) (h₁ : cyclicRayNormLowerBound) (h₂ : rayNormUpperBound)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ isRamifiedPrime K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ complexifiedRealPlaces K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ complexifiedRealPlaces K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        frobeniusCharacterProduct K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := isCyclic_of_injective_complexCharacter ψ hψ
  obtain ⟨m₀, hm₀, hmZeroProperty, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, hmZeroProperty, ?_⟩
  intro m hm hmProperty v hv
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have hOrderGeneratorEqCard : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hOrderGeneratorPos : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, hq0Prop, u, hu, hfu⟩ := exists_unramified_prime_frobenius_power hab g₀ (𝔞 := ⊤) top_ne_bot
  have hFrobOrderEqGenerator : orderOf (arithmeticFrobeniusOrOne K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have hqZeroNeBot : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, hQNotDvd, j, hj, hjProperty⟩ := exists_large_prime_order_odd_multiple hN₀ hOrderGeneratorPos 2
  have hQPos : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have hQNotMem : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, hBezout⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQNotDvd)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [hBezout, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, hExtensionProperty, hunr⟩ :=
    exists_cyclotomic_extension_unramified (K := K) (L := L) hQ
  have hSmulZetaEqPow : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := hSmulZetaEqPow a
    obtain ⟨j, hj⟩ := hSmulZetaEqPow b
    refine galois_eq_of_restrict_eq_and_root_eq hζ hExtensionProperty ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hUnram := hunr q₀ hq₀ hQNotMem hq0Prop
  obtain ⟨frobWitness, hFrobWitness⟩ := frobenius_restrict_and_cyclotomic_action hζ hExtensionProperty hab hab' hq₀ hQNotMem hq0Prop hUnram
  have hFrobPowSmulZeta : ∀ k : ℕ, arithmeticFrobeniusOrOne K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hFrobWitness, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (arithmeticFrobeniusOrOne K L' q₀ ^ k).restrictNormal L = arithmeticFrobeniusOrOne K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (arithmeticFrobeniusOrOne K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) frobWitness
  obtain ⟨φ, c, hφ, hconj, hConjProperty, hRestrictOrderEqTwo⟩ := exists_conj_inverting_root (L' := L') hQPos hζ v hv
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [hOrderGeneratorEqCard, ← hRestrictOrderEqTwo]; exact orderOf_dvd_natCard _
  have hkPos : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have hFrobSq : (arithmeticFrobeniusOrOne K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (arithmeticFrobeniusOrOne K L q₀) * j by rw [hFrobOrderEqGenerator, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hFrobNeOne : arithmeticFrobeniusOrOne K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hFrobOrderEqGenerator, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hkPos h2
    omega
  have hRestrictSqEqOne : (c.restrictNormal L) ^ 2 = 1 := by rw [← hRestrictOrderEqTwo]; exact pow_orderOf_eq_one _
  have hRestrictNeOne : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hRestrictOrderEqTwo; omega
  have hRestrictEqFrobPow : c.restrictNormal L = arithmeticFrobeniusOrOne K L q₀ ^ (k * j) :=
    cyclic_involution_unique _ _ hRestrictSqEqOne hFrobSq hRestrictNeOne hFrobNeOne
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [hjProperty, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hjProperty, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have hCastQSubOneEqNegOne : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = arithmeticFrobeniusOrOne K L' q₀ ^ (k * j) := by
    refine galois_eq_of_restrict_eq_and_root_eq hζ hExtensionProperty ?_ ?_
    · rw [hres, hRestrictEqFrobPow]
    · rw [hConjProperty, hFrobPowSmulZeta, primitiveRoot_pow_eq_iff_zmod hζ hQPos, Nat.cast_pow, hx, hCastQSubOneEqNegOne]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (arithmeticFrobeniusOrOne K L' q₀) with hHDef
  set E := IntermediateField.fixedField H with hEEq
  have hcMemH : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := fixedField_place_real_of_conj_mem H φ c hconj hcMemH
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with hFactorEq3
  have hComap2 : w₀.comap (algebraMap K E) = v.1 := by
    rw [hFactorEq3, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have hQCastNeZero : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have hIdealProductNeBot : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    ideal_mul_ne_bot _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, hGammaProperty, hGammaSubOneMemProduct, hGammaSpec2, hGammaAux⟩ := exists_congr_one_sign_at_place hIdealProductNeBot w₀ hw₀
  have hGammaSubOneMemSpanQ : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left hGammaSubOneMemProduct
  have hGammaSubOneMemMap : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right hGammaSubOneMemProduct
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := intNorm_sub_one_mem_of_sub_one_mem m hGammaSubOneMemMap
  have hCastIntNormEqNorm : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have hGammaNeZero : (γ : E) ≠ 0 := by exact_mod_cast hGammaProperty
  have hGammaNormProperty := norm_sign_at_real_places (K := K) hGammaNeZero w₀ hw₀ hGammaSpec2 hGammaAux
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [hCastIntNormEqNorm]; exact (hGammaNormProperty v.1 v.2).1 hComap2
  have hbw : ∀ w ∈ complexifiedRealPlaces K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [hCastIntNormEqNorm]
    exact (hGammaNormProperty w.1 w.2).2 (by rw [hComap2]; exact fun h => hwv (Subtype.ext h.symm))
  have hIntNormGammaNeZero : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have hSpanNeBot : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hSpanGammaCoprimeSpanQ : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right hGammaSubOneMemSpanQ)
  have hMaxIdeals : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ isRamifiedPrime K L' (P.under (𝓞 K)) := by
    intro P hP hSpanGammaLeP hSpanQLeP
    have hGammaMem : γ ∈ P := hSpanGammaLeP (Ideal.mem_span_singleton_self γ)
    have hUnderMaximal : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP hGammaSubOneMemSpanQ
      · have hL : isRamifiedPrime K L (P.under (𝓞 K)) := by
          by_contra hnBound
          exact hunr _ hUnderMaximal hQp hnBound hSpanQLeP
        have hmp : m ≤ P.under (𝓞 K) := hmProperty.trans ((hmZeroProperty _ hUnderMaximal).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp hGammaSubOneMemMap
    have h3 := P.sub_mem hGammaMem h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, hgSpec5, hgProperty⟩ := exists_frobenius_lift_of_coprime_ideal (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one hSpanNeBot hSpanGammaCoprimeSpanQ hMaxIdeals
  rw [Ideal.relNorm_singleton] at hgSpec5
  have hGammaConsequence := absNorm_congr_neg_one hGammaProperty hGammaSubOneMemSpanQ w₀ hw₀ hGammaSpec2 hGammaAux
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have hRestrictScalarsMemH : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have hRestrictSmul : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [hgProperty, hConjProperty, primitiveRoot_pow_eq_iff_zmod hζ hQPos, hGammaConsequence, hCastQSubOneEqNegOne]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem hcMemH) hRestrictScalarsMemH)
  have ht' : arithmeticFrobeniusOrOne K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have hFrobFix : arithmeticFrobeniusOrOne K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, hRestrictSmul, inv_smul_smul]
  have hAbsNormPowEqOne : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [hFrobPowSmulZeta] at hFrobFix
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact hFrobFix
    have h3 := (primitiveRoot_pow_eq_iff_zmod hζ hQPos _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have hFrobPowEqOne : arithmeticFrobeniusOrOne K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hFrobOrderEqGenerator]
    have hd := orderOf_dvd_of_pow_eq_one hAbsNormPowEqOne
    rw [hjProperty] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have hRestrictNormalEq : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans hFrobPowEqOne
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, hIntNormGammaNeZero, hb1, hbv, hbw, ?_⟩
  rw [hgSpec5]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← hRestrictNormalEq]
  exact faithfulCharacter_eq_neg_one_of_order_two ψ hψ hRestrictOrderEqTwo

end

end RayNormReciprocity

end Deduction2
