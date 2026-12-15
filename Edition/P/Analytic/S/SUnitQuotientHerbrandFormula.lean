/- Reading edition
Uses valuations and the permutation of primes above S to prove cohomology finiteness and
compute the Herbrand quotient of S-units modulo global units.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.L.LocalCongruenceAndPositivity
import P.Analytic.R.RamifiedPrimesFiniteness
import P.Analytic.P.PermutationModuleHerbrandQuotient
import P.Analytic.T.TateCohomologyProductsAndIsomorphisms
import P.Analytic.H.HerbrandQuotientOfFiniteIndexSubgroup

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma maximal_ideal_ne_bot2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def heightOneOfMaximal (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, maximal_ideal_ne_bot2 Q hQ⟩

private lemma valuation_one_of_mem_local_units (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ localCongruenceSubgroup M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [mem_localCongruence_iff] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma mem_global_units_of_valuation_one (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ integralUnitsSubgroup M := by
  have hWitness : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (hWitness v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma valuation_one_of_mem_global_units (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ integralUnitsSubgroup M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma intValuation_galois_smul (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma valuation_of_ne_zero_galois_conjugate (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (galoisUnitsMap K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((galoisUnitsMap K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_galois_smul σ v w hw a, intValuation_galois_smul σ v w hw b]

private lemma finiteIndex_of_single_multiples {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have hNNeZero : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) hNNeZero
      have h2 := Int.emod_lt (f x) hNNeZero
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) hNNeZero
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma herbrand_invariants_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = sigmaMap2 (e a)) :
    (hasFiniteTateCohomology σA n ↔ hasFiniteTateCohomology sigmaMap2 n) ∧ herbrandQuotient σA n = herbrandQuotient sigmaMap2 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := tateCohomology_equiv_of_addEquiv σA sigmaMap2 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold herbrandQuotient
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma exists_nonzero_mem_only_given_prime (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have hQNonZeroDivisor : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (maximal_ideal_ne_bot2 Q hQ)
  obtain ⟨k, hk, hClassPowEqOne⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, hQNonZeroDivisor⟩)).exists_pow_eq_one
  have hQPowNeBot : Q ^ k ≠ ⊥ := pow_ne_zero k (maximal_ideal_ne_bot2 Q hQ)
  have hQPowNonZeroDivisor : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero hQPowNeBot
  have hSubtypePowEq : (⟨Q ^ k, hQPowNonZeroDivisor⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, hQNonZeroDivisor⟩ ^ k :=
    Subtype.ext (by simp)
  have hQPowClassEqOne : ClassGroup.mk0 (⟨Q ^ k, hQPowNonZeroDivisor⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [hSubtypePowEq, map_pow, hClassPowEqOne]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff hQPowNonZeroDivisor).1 hQPowClassEqOne).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply hQPowNeBot
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' hNonzero hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact hNonzero (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev PrimesAboveSet (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma isMaximal_galois_smul (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma under_galois_smul (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma finite_primesAboveSet (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (PrimesAboveSet K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, hUnderMem2⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) hUnderMem2 ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma prime_count_dvd_finrank (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    primesAboveCount K M p ∣ Module.finrank K M := by
  have hMaximalSetEqPrimesOver : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : primesAboveCount K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [primesAboveCount, ← hMaximalSetEqPrimesOver, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def inverseGaloisPrimePerm (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (PrimesAboveSet K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, isMaximal_galois_smul σ⁻¹ Q.1 Q.2.1, by rw [under_galois_smul]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, isMaximal_galois_smul σ Q.1 Q.2.1, by rw [under_galois_smul]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma inverseGaloisPrimePerm_pow_apply (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : PrimesAboveSet K M S) :
    ((inverseGaloisPrimePerm S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem sUnit_quotient_herbrand_formula (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    hasFiniteTateCohomology (quotientUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (integralUnitsSubgroup M) (galoisUnits_mem_sUnits S σ)
        (galoisUnits_mem_integralUnits σ)) (Module.finrank K M) ∧
      herbrandQuotient (quotientUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (integralUnitsSubgroup M) (galoisUnits_mem_sUnits S σ)
        (galoisUnits_mem_integralUnits σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / primesAboveCount K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (PrimesAboveSet K M S) := finite_primesAboveSet S hS
  have : Fintype (PrimesAboveSet K M S) := Fintype.ofFinite _
  have hSubgroupLe : ∀ Q : PrimesAboveSet K M S, (integralUnitsSubgroup M).subgroupOf (unitsCongruentAwayFrom K M S) ≤
      ((heightOneOfMaximal Q.1 Q.2.1).valuationOfNeZero.comp (unitsCongruentAwayFrom K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact valuation_one_of_mem_global_units _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : PrimesAboveSet K M S → (unitsCongruentAwayFrom K M S ⧸ (integralUnitsSubgroup M).subgroupOf (unitsCongruentAwayFrom K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (hSubgroupLe Q)
  let F : Additive (unitsCongruentAwayFrom K M S ⧸ (integralUnitsSubgroup M).subgroupOf (unitsCongruentAwayFrom K M S)) →+
      (PrimesAboveSet K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have hFInjective : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply mem_global_units_of_valuation_one
    intro v
    by_cases hUnderMem : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, hUnderMem⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf] at hy2
      exact valuation_one_of_mem_local_units v _ (hy2 v.asIdeal ⟨v.isMaximal, hUnderMem⟩)
  have hequiv : ∀ q, F (quotientUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (integralUnitsSubgroup M)
      (galoisUnits_mem_sUnits S σ) (galoisUnits_mem_integralUnits σ) q) = permComposeEnd (inverseGaloisPrimePerm S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (valuation_of_ne_zero_galois_conjugate σ (heightOneOfMaximal (σ⁻¹ • Q.1) (isMaximal_galois_smul σ⁻¹ Q.1 Q.2.1))
      (heightOneOfMaximal Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, permComposeEnd (inverseGaloisPrimePerm S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective hFInjective
  have he : ∀ a, e (quotientUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (integralUnitsSubgroup M)
      (galoisUnits_mem_sUnits S σ) (galoisUnits_mem_integralUnits σ) a) =
        restrictAddEnd (permComposeEnd (inverseGaloisPrimePerm S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 hQEstimate hPairwise2 using fun Q : PrimesAboveSet K M S => exists_nonzero_mem_only_given_prime Q.1 Q.2.1
    have hNonzero : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : PrimesAboveSet K M S → Mˣ := fun Q => Units.mk0 _ (hNonzero Q)
    have hValuationOffQ : ∀ (Q : PrimesAboveSet K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v hWitness
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (hPairwise2 Q v.asIdeal v.isPrime hWitness)
    have hValuationNeOne : ∀ Q : PrimesAboveSet K M S, (heightOneOfMaximal Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (heightOneOfMaximal Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (hQEstimate Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have hUMem : ∀ Q, u Q ∈ unitsCongruentAwayFrom K M S := by
      intro Q
      simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf]
      rintro Q' ⟨hQPrimeMaximal, hQPrimeUnderNotMem⟩
      have hne' : Q' ≠ Q.1 := fun h => hQPrimeUnderNotMem (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, hPairwise2 Q Q' hQPrimeMaximal.isPrime hne',
        (Ideal.ne_top_iff_one _).1 hQPrimeMaximal.ne_top, by simp [u], by simp⟩
    let c : PrimesAboveSet K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((heightOneOfMaximal Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine finiteIndex_of_single_multiples F.range c (fun Q h => hValuationNeOne Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, hUMem Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (hValuationOffQ Q (heightOneOfMaximal Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : PrimesAboveSet K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (inverseGaloisPrimePerm S σ Q) = c' Q := fun Q => Subtype.ext (under_galois_smul σ⁻¹ Q.1)
  have hPermFinrankPowEqOne : inverseGaloisPrimePerm S σ ^ Module.finrank K M = 1 := by
    have hSigmaFinrankPowEqOne : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [inverseGaloisPrimePerm_pow_apply, inv_pow, hSigmaFinrankPowEqOne, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, hPMaximal, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, hPMaximal, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have hFiberOrbit : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (inverseGaloisPrimePerm S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have hTauMemZpowersInv : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hTauMemZpowersInv)
    exact ⟨i, Subtype.ext (by rw [inverseGaloisPrimePerm_pow_apply, hi, hτ])⟩
  have hFiberCard : ∀ p : S, Nat.card {Q : PrimesAboveSet K M S // c' Q = p} = primesAboveCount K M p.1 := by
    intro p
    rw [primesAboveCount]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨witness5, hWitnessSpec, hWitnessBound⟩ := herbrandQuotient_permutation_module (inverseGaloisPrimePerm S σ) (Module.finrank K M) hn hPermFinrankPowEqOne c' hc'
    hsurj hFiberOrbit
  have hRange6 := herbrandQuotient_finiteIndex_eq (permComposeEnd (inverseGaloisPrimePerm S σ)) (Module.finrank K M) witness5 F.range
    (restrictAddEnd (permComposeEnd (inverseGaloisPrimePerm S σ)) F.range hR) (fun _ => rfl)
  have hcong := herbrand_invariants_equiv _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (hRange6.1.2 hWitnessSpec), ?_⟩
  rw [hcong.2, hRange6.2, hWitnessBound, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [hFiberCard p, Nat.cast_div (prime_count_dvd_finrank p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (primesAboveCount_bounds (M := M) p.1 hp).1; omega)).ne'

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
