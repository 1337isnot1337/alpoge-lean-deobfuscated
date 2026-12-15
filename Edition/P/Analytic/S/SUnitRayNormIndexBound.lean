/- Reading edition
For a cyclic extension, bounds the relative index of the ray norm subgroup inside the
S-units by the size of the zeroth Tate cohomology of S-units, after identifying the norm
sum with the field norm.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem exists_coprime_denominator (q : Ideal (𝓞 K)) (hq : q.IsPrime) (hQNeBot4 : q ≠ ⊥) (a : K)
    (ha : a ≠ 0) : ∃ D N : 𝓞 K, D ∉ q ∧
      (a * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N ∨
        a⁻¹ * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : algebraMap (𝓞 K) K x ≠ 0 := by
    intro h; rw [h, zero_div] at hxy; exact ha hxy.symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hQNeBot4
    (Localization.AtPrime q)
  have hnot : ∀ (t w : q.primeCompl), (t : 𝓞 K) * w ∉ q := fun t w h =>
    (hq.mem_or_mem h).elim t.2 w.2
  rcases (ValuationRing.iff_dvd_total.mp inferInstance).total
      (algebraMap (𝓞 K) (Localization.AtPrime q) x)
      (algebraMap (𝓞 K) (Localization.AtPrime q) y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (y * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (x * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inr ?_⟩
    rw [← hxy, map_mul, map_mul, inv_div, div_mul_eq_mul_div, div_eq_iff hx0]
    linear_combination hw'
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (x * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (y * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inl ?_⟩
    rw [← hxy, map_mul, map_mul, div_mul_eq_mul_div, div_eq_iff hy0]
    linear_combination hw'

omit [NumberField K] [NumberField M] [IsGalois K M] in
private theorem numerator_not_mem_of_unit (q : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQq : Q.under (𝓞 K) = q) (b : K) (D N : 𝓞 K) (hD : D ∉ q)
    (hBEq6 : b * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) (X Y : 𝓞 M) (hX : X ∉ Q)
    (hXY : algebraMap K M b * (Y : M) = (X : M)) : N ∉ q := by
  intro hN
  rw [← hQq] at hN hD
  have h1 : algebraMap (𝓞 K) (𝓞 M) N ∈ Q := hN
  have h2 : algebraMap (𝓞 K) (𝓞 M) D ∉ Q := hD
  have h3 : X * algebraMap (𝓞 K) (𝓞 M) D = Y * algebraMap (𝓞 K) (𝓞 M) N := by
    apply RingOfIntegers.ext
    push_cast
    change (X : M) * algebraMap K M (algebraMap (𝓞 K) K D) =
      (Y : M) * algebraMap K M (algebraMap (𝓞 K) K N)
    rw [← hBEq6, map_mul, ← hXY]
    ring
  have h4 : X * algebraMap (𝓞 K) (𝓞 M) D ∈ Q := h3 ▸ Q.mul_mem_left Y h1
  rcases hQ.mem_or_mem h4 with h | h
  · exact hX h
  · exact h2 h

omit [IsGalois K M] in
private theorem mem_congruenceSubgroup_of_map (q : Ideal (𝓞 K)) (hq : q.IsMaximal) (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) (hQq : Q.under (𝓞 K) = q) (a : Kˣ)
    (ha : Units.map (algebraMap K M : K →* M) a ∈ localCongruenceSubgroup M Q 0) : a ∈ localCongruenceSubgroup K q 0 := by
  have hQPrime9 : q.IsPrime := hq.isPrime
  have hQP : Q.IsPrime := hQ.isPrime
  rw [mem_localCongruence_iff] at ha ⊢
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := ha
  have hXYEq : algebraMap K M (a : K) * (Y : M) = (X : M) := hXY
  have hQNeBot4 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)
  obtain ⟨D, N, hD, h | h⟩ := exists_coprime_denominator q hQPrime9 hQNeBot4 (a : K) a.ne_zero
  · have hN := numerator_not_mem_of_unit q Q hQP hQq (a : K) D N hD h X Y hX hXYEq
    exact ⟨N, D, hN, hD, h.symm ▸ rfl, by simp⟩
  · have hYX : algebraMap K M ((a : K)⁻¹) * (X : M) = (Y : M) := by
      rw [← hXYEq, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
    have hN := numerator_not_mem_of_unit q Q hQP hQq _ D N hD h Y X hY hYX
    refine ⟨D, N, hD, hN, ?_, by simp⟩
    change (a : K) * algebraMap (𝓞 K) K N = algebraMap (𝓞 K) K D
    rw [← h, ← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]

omit [IsGalois K M] in
private theorem sUnits_map_mem (S : Finset (Ideal (𝓞 K))) (a : Kˣ) (ha : a ∈ sUnitSubgroup K S) :
    Units.map (algebraMap K M : K →* M) a ∈ unitsCongruentAwayFrom K M S := by
  simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf]
  rintro Q ⟨hQ, hQOver⟩
  have hq : (Q.under (𝓞 K)).IsMaximal := by have := hQ; infer_instance
  simp only [sUnitSubgroup, Subgroup.mem_iInf] at ha
  have h := ha (Q.under (𝓞 K)) ⟨hq, hQOver⟩
  have hQPrime9 := hq.isPrime
  have hQP := hQ.isPrime
  rw [mem_localCongruence_iff] at h ⊢
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h
  refine ⟨algebraMap (𝓞 K) (𝓞 M) x, algebraMap (𝓞 K) (𝓞 M) y, hx, hy, ?_, by simp⟩
  change algebraMap K M (a : K) * algebraMap K M (y : K) = algebraMap K M (x : K)
  rw [← map_mul, hxy]

private theorem fixed_sUnit_descends (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (u : Mˣ) (hu : u ∈ unitsCongruentAwayFrom K M S)
    (hfix : σ (u : M) = u) : ∃ a ∈ sUnitSubgroup K S, Units.map (algebraMap K M : K →* M) a = u := by
  have hFixed : ∀ g : Gal(M/K), g (u : M) = u := by
    have hs : σ ∈ MulAction.stabilizer Gal(M/K) (u : M) := hfix
    intro g
    exact (Subgroup.zpowers_le.mpr hs) (hσ g)
  obtain ⟨a0, ha0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : M)).mpr hFixed
  have h0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at ha0
    exact u.ne_zero ha0.symm
  have hUnitsMap : Units.map (algebraMap K M : K →* M) (Units.mk0 a0 h0) = u :=
    Units.ext (by simpa using ha0)
  refine ⟨Units.mk0 a0 h0, ?_, hUnitsMap⟩
  simp only [sUnitSubgroup, Subgroup.mem_iInf]
  rintro q ⟨hq, hqOver⟩
  have := hq
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le)
  apply mem_congruenceSubgroup_of_map q hq Q hQ hQq
  rw [hUnitsMap]
  simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf] at hu
  exact hu Q ⟨hQ, hQq ▸ hqOver⟩

private theorem prod_generator_powers_eq_algebra_map_norm (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (y : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) y = algebraMap K M (Algebra.norm K y) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  intro i hi j hj hij
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) hij

private theorem restrictedUnitsEnd_pow_apply_sUnits (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (z : Additive (unitsCongruentAwayFrom K M S)) (i : ℕ) :
    (((Additive.toMul ((restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ) ^ i) z) : unitsCongruentAwayFrom K M S) : Mˣ) : M) =
      (σ ^ i) (((z.toMul : unitsCongruentAwayFrom K M S) : Mˣ) : M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl

private theorem normSumEnd_sUnits_eq_norm (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Additive (unitsCongruentAwayFrom K M S)) :
    (((Additive.toMul (normSumEnd (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ)) (Module.finrank K M) z) : unitsCongruentAwayFrom K M S) : Mˣ) : M) =
      algebraMap K M (Algebra.norm K (((z.toMul : unitsCongruentAwayFrom K M S) : Mˣ) : M)) := by
  rw [← prod_generator_powers_eq_algebra_map_norm σ hσ]
  unfold normSumEnd
  induction Module.finrank K M with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← restrictedUnitsEnd_pow_apply_sUnits S σ z n]
    rfl

theorem relIndex_rayNorm_le_card_tate (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : Ideal (𝓞 K) → ℕ)
    (hfin : Finite (FixedPointsModNorm (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) (Module.finrank K M))) :
    (rayNormSubgroup K M S k).relIndex (sUnitSubgroup K S) ≤
      Nat.card (FixedPointsModNorm (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) (Module.finrank K M)) := by
  classical
  set φ := restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ) with hφ
  have hKerIff : ∀ x : Additive (unitsCongruentAwayFrom K M S), x ∈ (1 - φ).ker ↔ φ x = x := by
    intro x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have hCoeMul : ∀ z w : Additive (unitsCongruentAwayFrom K M S),
      (((Additive.toMul z : unitsCongruentAwayFrom K M S) : Mˣ) : M) =
        (((Additive.toMul w : unitsCongruentAwayFrom K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  let ι : sUnitSubgroup K S →* unitsCongruentAwayFrom K M S :=
    ((Units.map (algebraMap K M : K →* M)).comp (sUnitSubgroup K S).subtype).codRestrict _
      (fun a => sUnits_map_mem S a a.2)
  have hImageMemKer : ∀ x : Additive (sUnitSubgroup K S), MonoidHom.toAdditive ι x ∈ (1 - φ).ker := by
    intro x
    rw [hKerIff]
    apply hCoeMul
    change σ (algebraMap K M ((Additive.toMul x : sUnitSubgroup K S) : Kˣ)) =
      algebraMap K M ((Additive.toMul x : sUnitSubgroup K S) : Kˣ)
    exact AlgEquiv.commutes σ _
  let ψ : Additive (sUnitSubgroup K S) →+ (1 - φ).ker := (MonoidHom.toAdditive ι).codRestrict _ hImageMemKer
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have h' := congrArg (fun y : (1 - φ).ker =>
        (((Additive.toMul (y : Additive (unitsCongruentAwayFrom K M S)) : unitsCongruentAwayFrom K M S) : Mˣ) : M)) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact (algebraMap K M).injective h'
    · rintro ⟨y, hy⟩
      rw [hKerIff] at hy
      obtain ⟨a, ha, hay⟩ := fixed_sUnit_descends S σ hσ ((Additive.toMul y : unitsCongruentAwayFrom K M S) : Mˣ)
        (Additive.toMul y).2 (congrArg (fun w : Additive (unitsCongruentAwayFrom K M S) =>
          (((Additive.toMul w : unitsCongruentAwayFrom K M S) : Mˣ) : M)) hy)
      refine ⟨Additive.ofMul ⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply hCoeMul
      exact congrArg (fun v : Mˣ => (v : M)) hay
  let e := AddEquiv.ofBijective ψ hψ
  let L := (rayNormSubgroup K M S k).subgroupOf (sUnitSubgroup K S)
  let F : (1 - φ).ker →+ Additive (sUnitSubgroup K S ⧸ L) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' L)).comp e.symm.toAddMonoidHom
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective L (Additive.toMul t)
    refine ⟨e (Additive.ofMul s), ?_⟩
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm (e (Additive.ofMul s))))) = t
    rw [AddEquiv.symm_apply_apply, toMul_ofMul, hs, ofMul_toMul]
  have hN : (normSumEnd φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker ≤ F.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hy
    let nz : sUnitSubgroup K S := ⟨Units.map (Algebra.norm K : M →* K)
      ((Additive.toMul z : unitsCongruentAwayFrom K M S) : Mˣ), norm_mem_sUnitSubgroup S _ (Additive.toMul z).2⟩
    have heEq : e (Additive.ofMul nz) = y := by
      apply Subtype.ext
      apply hCoeMul
      rw [← hz]
      exact (normSumEnd_sUnits_eq_norm S σ hσ z).symm
    have hsy : e.symm y = Additive.ofMul nz := by rw [← heEq, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm y))) = 0
    rw [hsy, toMul_ofMul, ← ofMul_one]
    congr 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact norm_mem_rayNormSubgroup S k _
  let G := QuotientAddGroup.lift _ F hN
  have hGSurj : Function.Surjective G := by
    intro t
    obtain ⟨y, rfl⟩ := hFs t
    exact ⟨QuotientAddGroup.mk y, rfl⟩
  change Nat.card (sUnitSubgroup K S ⧸ L) ≤ Nat.card (FixedPointsModNorm φ (Module.finrank K M))
  exact Nat.card_le_card_of_surjective (α := FixedPointsModNorm φ (Module.finrank K M)) G hGSurj

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
