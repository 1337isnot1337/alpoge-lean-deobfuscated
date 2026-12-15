/- Reading edition
Constructs a surjective valuation homomorphism onto integer vectors indexed by primes
above a fixed prime, identifying its kernel and Galois action.
-/

import Mathlib
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.A.AdicCountsAndLocalUnitSubgroup

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

namespace PrimesAbove

open NumberField

open IsDedekindDomain FractionalIdeal

private noncomputable def heightOneOfMaximal2 (M : Type) [Field M] [NumberField M] (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩

private noncomputable def principalIdealOrder2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z : M) : ℤ :=
  count M v (spanSingleton (nonZeroDivisors (𝓞 M)) z)

private theorem principal_ideal_order_mul (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : principalIdealOrder2 M v (z * w) = principalIdealOrder2 M v z + principalIdealOrder2 M v w := by
  unfold principalIdealOrder2
  rw [← spanSingleton_mul_spanSingleton, count_mul M v (spanSingleton_ne_zero_iff.mpr hz)
    (spanSingleton_ne_zero_iff.mpr hw)]

private theorem principal_ideal_order_one (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M)) :
    principalIdealOrder2 M v 1 = 0 := by
  unfold principalIdealOrder2
  rw [spanSingleton_one, count_one]

private theorem principal_ideal_order_div (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : principalIdealOrder2 M v (z / w) = principalIdealOrder2 M v z - principalIdealOrder2 M v w := by
  have h := principal_ideal_order_mul M v (z / w) w (div_ne_zero hz hw) hw
  rw [div_mul_cancel₀ z hw] at h
  omega

private theorem principal_ideal_order_eq_of_exact_pow (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (n : ℕ) (h1 : r ∈ v.asIdeal ^ n) (h2 : r ∉ v.asIdeal ^ (n + 1)) :
    principalIdealOrder2 M v (algebraMap (𝓞 M) M r) = n := by
  have hr : r ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hs : Ideal.span {r} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hr
  unfold principalIdealOrder2
  rw [← coeIdeal_span_singleton, count_coe M v hs,
    Ideal.count_associates_factors_eq hs v.isPrime v.ne_bot,
    Ideal.count_normalizedFactors_eq (p := v.asIdeal)
      ((Ideal.span_singleton_le_iff_mem _).mpr h1)
      (by rwa [Ideal.span_singleton_le_iff_mem])]

private theorem exists_mem_pow_not_mem_succ_pow (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (hr : r ≠ 0) : ∃ n : ℕ, r ∈ v.asIdeal ^ n ∧ r ∉ v.asIdeal ^ (n + 1) := by
  classical
  have hex : ∃ n : ℕ, r ∉ v.asIdeal ^ n := by
    by_contra h
    push Not at h
    apply hr
    have hb := Ideal.iInf_pow_eq_bot_of_isDomain (I := v.asIdeal) v.isPrime.ne_top
    rw [← Ideal.mem_bot, ← hb, Ideal.mem_iInf]
    exact h
  have hn : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at this
    exact this
  · rw [← Nat.succ_eq_add_one, ← hm]
    exact Nat.find_spec hex

private theorem galRestrict_mem_pow_iff {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (I : Ideal (𝓞 M)) (r : 𝓞 M) (k : ℕ) :
    galRestrict (𝓞 K) K M (𝓞 M) σ r ∈ I ^ k ↔
      r ∈ (I.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ^ k := by
  set τ := galRestrict (𝓞 K) K M (𝓞 M) σ
  have e : ∀ J : Ideal (𝓞 M), J.comap τ = J.map (τ.symm : 𝓞 M →+* 𝓞 M) := by
    intro J
    exact (Ideal.map_comap_of_equiv (τ.symm : 𝓞 M ≃+* 𝓞 M)).symm
  rw [← Ideal.mem_comap, e, e, Ideal.map_pow]

private theorem valuation_order_galois_comap {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = v.asIdeal.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) (r : 𝓞 M) (hr : r ≠ 0) :
    principalIdealOrder2 M v (σ (algebraMap (𝓞 M) M r)) = principalIdealOrder2 M w (algebraMap (𝓞 M) M r) := by
  obtain ⟨n, h1, h2⟩ := exists_mem_pow_not_mem_succ_pow M w r hr
  rw [← algebraMap_galRestrict_apply (𝓞 K) σ r, principal_ideal_order_eq_of_exact_pow M w r n h1 h2]
  rw [hw, ← galRestrict_mem_pow_iff] at h1 h2
  exact principal_ideal_order_eq_of_exact_pow M v _ n h1 h2

private theorem exists_single_valuation_vector (M : Type) [Field M] [NumberField M] {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : ι → HeightOneSpectrum (𝓞 M)) (hP : Function.Injective P) (i : ι) :
    ∃ y : 𝓞 M, y ≠ 0 ∧ ∀ j, principalIdealOrder2 M (P j) (algebraMap (𝓞 M) M y) = if j = i then 1 else 0 := by
  classical
  obtain ⟨π, hPiMemIdeal, hPiNotMemSquare⟩ : ∃ π, π ∈ (P i).asIdeal ∧ π ∉ (P i).asIdeal ^ 2 := by
    have := Ideal.pow_lt_self (P i).asIdeal (P i).ne_bot (P i).isPrime.ne_top 2 le_rfl
    obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt this
    exact ⟨π, h1, h2⟩
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun j => (P j).asIdeal) (fun j => if j = i then 2 else 1)
    (fun j _ => Ideal.prime_of_isPrime (P j).ne_bot (P j).isPrime)
    (fun j _ k _ hjk h => hjk (hP (HeightOneSpectrum.ext h)))
    (fun j => if j.1 = i then π else 1)
  have hyi := hy i (Finset.mem_univ i)
  simp only [ite_true] at hyi
  have hy2 : y ∉ (P i).asIdeal ^ 2 := by
    intro h
    apply hPiNotMemSquare
    have := Ideal.sub_mem _ h hyi
    simpa using this
  have hy0 : y ≠ 0 := fun h => hy2 (h ▸ Submodule.zero_mem _)
  refine ⟨y, hy0, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true]
    have hy1 : y ∈ (P j).asIdeal ^ 1 := by
      rw [pow_one]
      have h' := Ideal.pow_le_self (two_ne_zero) hyi
      have := Ideal.add_mem _ h' hPiMemIdeal
      simpa using this
    exact_mod_cast principal_ideal_order_eq_of_exact_pow M (P j) y 1 hy1 hy2
  · have hYAtJ := hy j (Finset.mem_univ j)
    simp only [hj, ite_false, pow_one] at hYAtJ
    simp only [hj, ite_false]
    have hYNotMemIdealPow : y ∉ (P j).asIdeal ^ (0 + 1) := by
      intro h
      rw [zero_add, pow_one] at h
      have := Ideal.sub_mem _ h hYAtJ
      simp only [sub_sub_cancel] at this
      exact (P j).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have := principal_ideal_order_eq_of_exact_pow M (P j) y 0 (by simp) hYNotMemIdealPow
    exact_mod_cast this

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem exists_equivariant_valuation_map (σ : Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
    (hπ : ∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    ∃ φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ),
      Function.Surjective φ ∧
      (∀ x : Mˣ, φ x = 1 ↔ ∀ Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
        x ∈ localCongruenceSubgroup M Q.1 0) ∧
      ∀ x : Mˣ, φ (Units.map (σ : M →* M) x) =
        Multiplicative.ofAdd (Multiplicative.toAdd (φ x) ∘ π) := by
  classical
  let h : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → HeightOneSpectrum (𝓞 M) :=
    fun Q => heightOneOfMaximal2 M Q.1 Q.2.1
  have hinj : Function.Injective h := fun Q Q' e =>
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal e)
  have hAlgebraMapInj : Function.Injective (algebraMap (𝓞 M) M) := IsFractionRing.injective (𝓞 M) M
  let φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun Q => principalIdealOrder2 M (h Q) (x : M))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_one, Units.val_one, principal_ideal_order_one, Pi.zero_apply]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, Units.val_mul]
        exact principal_ideal_order_mul M _ _ _ x.ne_zero y.ne_zero }
  have hφ : ∀ x Q, Multiplicative.toAdd (φ x) Q = principalIdealOrder2 M (h Q) (x : M) := fun _ _ => rfl
  have hp0 : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ 0 := by
    have hpb : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [Ne, Submodule.zero_eq_bot]
    exact Ideal.map_ne_bot_of_ne_bot hpb
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have := (Ideal.finite_factors hp0).to_subtype
    refine Finite.of_injective
      (β := {v : HeightOneSpectrum (𝓞 M) | v.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p})
      (fun Q => ⟨h Q, ?_⟩) ?_
    · show Q.1 ∣ _
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact Q.2.2.ge
    · intro Q Q' e
      exact hinj (congrArg Subtype.val e)
  let _ := Fintype.ofFinite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f
    choose y hy0 hy using fun Q => exists_single_valuation_vector M h hinj Q
    let u : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → Mˣ := fun Q =>
      Units.mk0 (algebraMap (𝓞 M) M (y Q)) ((map_ne_zero_iff _ hAlgebraMapInj).mpr (hy0 Q))
    have hu : ∀ Q, φ (u Q) = Multiplicative.ofAdd (Pi.single Q 1) := by
      intro Q
      apply Multiplicative.toAdd.injective
      funext Q'
      rw [hφ, toAdd_ofAdd, Pi.single_apply]
      exact hy Q Q'
    refine ⟨∏ Q, u Q ^ (Multiplicative.toAdd f Q), ?_⟩
    rw [map_prod]
    simp only [map_zpow, hu, ← ofAdd_zsmul, ← ofAdd_sum]
    apply Multiplicative.toAdd.injective
    funext Q'
    simp [Finset.sum_apply, Pi.single_apply]
  · intro x
    have e1 : φ x = 1 ↔ ∀ Q, principalIdealOrder2 M (h Q) (x : M) = 0 := by
      rw [← funext_iff (g := fun _ => (0 : ℤ))]
      constructor
      · intro e
        funext Q
        rw [← hφ, e]
        rfl
      · intro e
        apply Multiplicative.toAdd.injective
        funext Q
        rw [hφ]
        exact congrFun e Q
    rw [e1]
    exact forall_congr' fun Q => (PrimeSet.mem_localCongruenceSubgroup_zero_iff (h Q) x).symm
  · intro x
    apply Multiplicative.toAdd.injective
    funext Q
    rw [toAdd_ofAdd, Function.comp_apply, hφ, hφ]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
    have hBNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (𝓞 M) M b ≠ 0 := (map_ne_zero_iff _ hAlgebraMapInj).mpr hBNeZero
    have ha' : algebraMap (𝓞 M) M a ≠ 0 := by
      intro e
      rw [e, zero_div] at hab
      exact x.ne_zero hab.symm
    have ha0 : a ≠ 0 := fun e => ha' (by rw [e, map_zero])
    have hσ : ((Units.map (σ : M →* M) x : Mˣ) : M) = σ (algebraMap (𝓞 M) M a) / σ (algebraMap (𝓞 M) M b) := by
      change σ (x : M) = _
      rw [← hab, map_div₀]
    rw [hσ, ← hab, principal_ideal_order_div M _ _ _ ((map_ne_zero σ).mpr ha') ((map_ne_zero σ).mpr hb'),
      principal_ideal_order_div M _ _ _ ha' hb', valuation_order_galois_comap σ (h Q) (h (π Q)) (hπ Q) a ha0,
      valuation_order_galois_comap σ (h Q) (h (π Q)) (hπ Q) b hBNeZero]

end PrimesAbove

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
