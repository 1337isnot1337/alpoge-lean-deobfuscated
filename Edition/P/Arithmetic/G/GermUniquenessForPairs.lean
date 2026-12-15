/- Reading edition
Shows that within a generated subalgebra containing a transcendental element, vanishing of
the first coordinate forces vanishing of the second, then proves germ uniqueness by
contradiction.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.A.AlgebraicElementsAreConstants
import P.Arithmetic.R.RatioSubalgebrasOfPairs

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module Polynomial

namespace GermSeparation

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem snd_eq_zero_of_fst_eq_zero
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ stableQuotientAlgebra U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ stableQuotientAlgebra U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have hAevalMem : ∀ r : k[X], aeval x r ∈ stableQuotientAlgebra U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := fst_eq_zero_of_snd_eq_zero hsep hs hs1 (hAevalMem r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra hSq
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := exists_poly_relation_nonzero_constant (hfin x.2 hnc) hSq
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ stableQuotientAlgebra U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hAevalMem _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have hzFst : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := fst_eq_zero_of_snd_eq_zero hsep hs hs1 hz hz2
  rw [hzFst] at h
  exact hx1 ⟨c 0, hc0, h⟩

end GermSeparation

open GermSeparation in
theorem germ_uniqueness_of_generic_roots : GermUniquenessOfRatioGeneration := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U hUSub hdim
  by_contra hNonzero
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => hNonzero ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have hFstInj2 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => hUSub.inj u hu (Or.inl h)
  have hSndInj : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => hUSub.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (hFstInj2 s hs h)
  have hsSndNe : s.2 ≠ 0 := fun h => hs0 (hSndInj s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra hNotExists4
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => hNotExists4 ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := algebraic_mem_range_of_algClosed halg
      have h0 : u - c • s = 0 := hFstInj2 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.poleDegree k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ stableQuotientAlgebra U hs :=
      mul_inv_pow_mem_quotient hs hs1 hsSndNe (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := snd_eq_zero_of_fst_eq_zero hfin hsep hs hs1 hx' hxt
      (mul_inv_pow_mem_quotient hs hs1 hsSndNe ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero hsSndNe))
  have hFinrankFst : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (hFstInj2 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have hFinrankSnd : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (hSndInj _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have hWeightX : ((2 : ℤ) • X.K + 0).indexWeight = 4 * (g : ℤ) - 4 := by
    rw [add_zero, Divisor2.degree_zsmul, hC.degreeAdd k F X, hUSub.genus2.1]
    ring
  have hWeightXPrime : ((2 : ℤ) • X'.K + 0).indexWeight = 4 * (g : ℤ) - 4 := by
    rw [add_zero, Divisor2.degree_zsmul, hC.degreeAdd k F' X', hUSub.genus2.2]
    ring
  have hFstLe : U.map (LinearMap.fst k F F') ≤ riemannRochSpace2 k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (hUSub.le hu)).1
  have hSndLe : U.map (LinearMap.snd k F F') ≤ riemannRochSpace2 k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (hUSub.le hu)).2
  have hBoundFst := hB k F _ _ hFstLe (by rw [hWeightX, hFinrankFst]; omega) (by rw [hFinrankFst]; omega)
  have hBoundSnd := hB k F' _ _ hSndLe (by rw [hWeightXPrime, hFinrankSnd]; omega) (by rw [hFinrankSnd]; omega)
  have hG : ∀ {p : F × F'}, p ∈ ratioSubalgebra U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    fst_eq_zero_iff_snd2 hiff hp
  have hSurjFst : Function.Surjective ((AlgHom.fst k F F').comp (ratioSubalgebra U).val) := by
    refine surjective_of_inverse_and_gen _ _ ?_ hBoundFst ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, inv_mem_ratioSubalgebra hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (ratioSubalgebra U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [hSndInj u' hu' h2]; rfl)
        exact ⟨_, ratio_mem_ratioSubalgebra hu hu' h h2, rfl⟩
  have hSurjSnd : Function.Surjective ((AlgHom.snd k F F').comp (ratioSubalgebra U).val) := by
    refine surjective_of_inverse_and_gen _ _ ?_ hBoundSnd ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, inv_mem_ratioSubalgebra hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (ratioSubalgebra U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [hFstInj2 u' hu' h1]; rfl)
        exact ⟨_, ratio_mem_ratioSubalgebra hu hu' h1 h, rfl⟩
  have hFstCompInj : Function.Injective ((AlgHom.fst k F F').comp (ratioSubalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have tangent_extension_proof : Function.Injective ((AlgHom.snd k F F').comp (ratioSubalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact hUSub.notIsomorphic.false
    ((AlgEquiv.ofBijective _ ⟨hFstCompInj, hSurjFst⟩).symm.trans (AlgEquiv.ofBijective _ ⟨tangent_extension_proof, hSurjSnd⟩))

end ArithmeticCore.ValuedFunctionFields.Pair
