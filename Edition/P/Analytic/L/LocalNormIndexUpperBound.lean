/- Reading edition
Shows the index of higher local units joined with any subgroup containing local norms is
at most the global local norm index, which is nonzero, via weak approximation.
-/

import Mathlib
import P.Analytic.L.LocalHigherUnitGroups

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

private lemma valued_algebraMap_eq_valuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : K) :
    Valued.v (algebraMap K (v.adicCompletion K) c) = v.valuation K c :=
  valuedAdicCompletion_eq_valuation' v c

private lemma valuation_coe_eq_intValuation2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    v.valuation K (x : K) = v.intValuation x :=
  valuation_of_algebraMap v x

private lemma ofAdd_neg_eq_exp (k : ℕ) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-(k : ℤ)) := rfl

private lemma congruenceSubgroup_le_comap_higherUnits (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    localCongruenceSubgroup K v.asIdeal k ≤ (higherUnitSubgroup K v k).comap
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)) := by
  unfold localCongruenceSubgroup
  rw [Subgroup.closure_le]
  rintro a ⟨x, y, hx, hy, he, hm⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  apply Subgroup.subset_closure
  have hy0 : (y : K) ≠ 0 := by
    intro h
    apply hy
    have : y = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hxv : v.valuation K (x : K) = 1 := by
    rw [valuation_coe_eq_intValuation2]
    exact intValuation_eq_one_iff.mpr hx
  have hyv : v.valuation K (y : K) = 1 := by
    rw [valuation_coe_eq_intValuation2]
    exact intValuation_eq_one_iff.mpr hy
  have hxy : v.valuation K ((x : K) - (y : K)) ≤ WithZero.exp (-(k : ℤ)) := by
    have : ((x : K) - (y : K)) = ((x - y : 𝓞 K) : K) := by push_cast; ring
    rw [this, valuation_coe_eq_intValuation2]
    exact (intValuation_le_pow_iff_mem v _ k).mpr hm
  have haK : (a : K) = (x : K) / (y : K) := by
    rw [eq_div_iff hy0]
    exact he
  refine ⟨?_, ?_⟩
  · rw [Units.coe_map, MonoidHom.coe_coe, valued_algebraMap_eq_valuation, haK, map_div₀, hxv, hyv, div_one]
  · rw [Units.coe_map, MonoidHom.coe_coe, ofAdd_neg_eq_exp]
    have h1 : algebraMap K (v.adicCompletion K) (a : K) - 1 =
        algebraMap K (v.adicCompletion K) ((a : K) - 1) := by
      rw [map_sub, map_one]
    have h2 : (a : K) - 1 = ((x : K) - (y : K)) / (y : K) := by
      rw [haK]
      field_simp
    rw [h1, valued_algebraMap_eq_valuation, h2, map_div₀, hyv, div_one]
    exact hxy

private lemma exists_global_unit_approx (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    ∃ a : Kˣ, (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)⁻¹ * x ∈
      higherUnitSubgroup K v k := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hx0 : (x : v.adicCompletion K) ≠ 0 := x.ne_zero
  have hValNeZero3 : Valued.v (x : v.adicCompletion K) ≠ 0 := by
    rwa [ne_eq, Valuation.zero_iff]
  set z : v.adicCompletion K := (x : v.adicCompletion K) * algebraMap K (v.adicCompletion K) ((π : K) ^ k)
    with hz
  have hValZEq : Valued.v z = Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [hz, Valuation.map_mul, valued_algebraMap_eq_valuation, map_pow, valuation_coe_eq_intValuation2, hπ, ← WithZero.exp_nsmul]
    congr 2
    simp
  have hValZNeZero : Valued.v z ≠ 0 := by
    rw [hValZEq]
    exact mul_ne_zero hValNeZero3 (by simp)
  have hs : {y : v.adicCompletion K | Valued.v (y - x) < Valued.v z} ∈ nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (Valued.v.restrict z) (by simpa using hValZNeZero), fun y hy => ?_⟩
    exact (Valuation.restrict_lt_iff _).mp hy
  obtain ⟨_, hy, a, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v (x : v.adicCompletion K)) _ hs
  have hy' : Valued.v (algebraMap K (v.adicCompletion K) a - x) <
      Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [← hValZEq]
    exact hy
  have hExpNegKLeOne : WithZero.exp (-(k : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hlt : Valued.v (algebraMap K (v.adicCompletion K) a - x) < Valued.v (x : v.adicCompletion K) :=
    lt_of_lt_of_le hy' (mul_le_of_le_one_right' hExpNegKLeOne)
  have hav : Valued.v (algebraMap K (v.adicCompletion K) a) = Valued.v (x : v.adicCompletion K) :=
    Valuation.map_eq_of_sub_lt _ hlt
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero] at hav
    exact hValNeZero3 hav.symm
  have hMapANeZero : algebraMap K (v.adicCompletion K) a ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact ha0
  refine ⟨Units.mk0 a ha0, Subgroup.subset_closure ⟨?_, ?_⟩⟩
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      Valuation.map_mul, map_inv₀, hav, inv_mul_cancel₀ hValNeZero3]
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      ofAdd_neg_eq_exp]
    have h1 : (algebraMap K (v.adicCompletion K) a)⁻¹ * (x : v.adicCompletion K) - 1 =
        (algebraMap K (v.adicCompletion K) a)⁻¹ * ((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) a) := by
      field_simp
    rw [h1, Valuation.map_mul, map_inv₀, hav, Valuation.map_sub_swap]
    rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hValNeZero3)]
    exact hy'.le

private lemma pow_finrank_mem_normSubgroup (u : Kˣ) : u ^ Module.finrank K M ∈ normSubgroup K M :=
  ⟨Units.map (algebraMap K M : K →* M) u, Units.ext (by simp [Algebra.norm_algebraMap])⟩

private lemma localIndex_ne_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    localUnitNormIndex K M v.asIdeal k ≠ 0 := by
  classical
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hPiCastNeZero : (π : K) ≠ 0 := by
    intro h
    have h' : π = 0 := by exact_mod_cast h
    rw [h', map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set piUnit : Kˣ := Units.mk0 (π : K) hPiCastNeZero with hPowEq11
  set n := Module.finrank K M with hn
  have hnpos : 0 < n := Module.finrank_pos
  set I : Ideal (𝓞 K) := v.asIdeal ^ (k + 1) with hI
  have hI0 : I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  have hQuotSurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  set rep := Function.surjInv hQuotSurj with hRep8
  have hrep : ∀ q, Ideal.Quotient.mk I (rep q) = q := Function.surjInv_eq hQuotSurj
  let g : Fin n × (𝓞 K ⧸ I) × (𝓞 K ⧸ I) → Kˣ ⧸ (localCongruenceSubgroup K v.asIdeal k ⊔ normSubgroup K M) := fun t =>
    if h : ((rep t.2.1 : 𝓞 K) : K) ≠ 0 ∧ ((rep t.2.2 : 𝓞 K) : K) ≠ 0 then
      ((piUnit ^ (t.1 : ℕ) * Units.mk0 (((rep t.2.1 : 𝓞 K) : K) / ((rep t.2.2 : 𝓞 K) : K))
        (div_ne_zero h.1 h.2) : Kˣ) : Kˣ ⧸ (localCongruenceSubgroup K v.asIdeal k ⊔ normSubgroup K M))
    else 1
  have hIp : I ≤ v.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero k)
  have hILeIdealPow : I ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have hCastNeZeroOfNotMem : ∀ r : 𝓞 K, r ∉ v.asIdeal → (r : K) ≠ 0 := by
    intro r hr h
    apply hr
    have : r = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hav : v.valuation K (a : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact a.ne_zero
    set z := WithZero.log (v.valuation K (a : K)) with hz
    set b : Kˣ := a * piUnit ^ z with hb
    have hValPiUnitEq : v.valuation K (piUnit : K) = WithZero.exp (-1 : ℤ) := by
      rw [hPowEq11, Units.val_mk0, valuation_coe_eq_intValuation2, hπ]
    have hbv : v.valuation K (b : K) = 1 := by
      rw [hb, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hValPiUnitEq,
        ← WithZero.exp_log hav, ← hz, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    obtain ⟨m, d, hMulDenomEq⟩ := exists_primeCompl_mul_eq_of_integer v (b : K) hbv.le
    have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
    have hBDCastEqM : (b : K) * ((d : 𝓞 K) : K) = ((m : 𝓞 K) : K) := hMulDenomEq
    have hm : m ∉ v.asIdeal := by
      rw [← intValuation_eq_one_iff, ← valuation_coe_eq_intValuation2, ← hBDCastEqM, map_mul, hbv, one_mul,
        valuation_coe_eq_intValuation2, intValuation_eq_one_iff]
      exact hd
    have h1 : rep (Ideal.Quotient.mk I m) - m ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have h2 : rep (Ideal.Quotient.mk I (d : 𝓞 K)) - (d : 𝓞 K) ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have hr1 : rep (Ideal.Quotient.mk I m) ∉ v.asIdeal := by
      intro h
      apply hm
      have := sub_mem h (hIp h1)
      simpa using this
    have hRepDNotMem : rep (Ideal.Quotient.mk I (d : 𝓞 K)) ∉ v.asIdeal := by
      intro h
      apply hd
      have := sub_mem h (hIp h2)
      simpa using this
    set i : ℤ := (-z) % (n : ℤ) with hi
    set q : ℤ := (-z) / (n : ℤ) with hq
    have hINonneg : 0 ≤ i := Int.emod_nonneg _ (by exact_mod_cast hnpos.ne')
    have hILtN : i < n := Int.emod_lt_of_pos _ (by exact_mod_cast hnpos)
    refine ⟨(⟨i.toNat, by omega⟩, Ideal.Quotient.mk I m, Ideal.Quotient.mk I (d : 𝓞 K)), ?_⟩
    dsimp only [g]
    split_ifs with hc
    swap
    · exact absurd ⟨hCastNeZeroOfNotMem _ hr1, hCastNeZeroOfNotMem _ hRepDNotMem⟩ hc
    rw [QuotientGroup.eq]
    set r1 := rep (Ideal.Quotient.mk I m) with hRepM
    set r2 := rep (Ideal.Quotient.mk I (d : 𝓞 K)) with hRepD
    set w : Kˣ := Units.mk0 ((r1 : K) / (r2 : K)) (div_ne_zero hc.1 hc.2) with hw
    have ha : a = piUnit ^ (i.toNat : ℕ) * b * (piUnit ^ q) ^ n := by
      have e1 : a = b * piUnit ^ (-z) := by
        rw [hb, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      have e2 : (piUnit ^ (i.toNat : ℕ) : Kˣ) = piUnit ^ i := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hINonneg]
      have hPiUnitPowDecomp : piUnit ^ (-z) = piUnit ^ i * (piUnit ^ q) ^ n := by
        rw [← zpow_natCast (piUnit ^ q), ← zpow_mul, ← zpow_add]
        congr 1
        have := Int.emod_add_mul_ediv (-z) (n : ℤ)
        rw [← hi, ← hq] at this
        linarith
      rw [e2, e1, hPiUnitPowDecomp, ← mul_assoc, mul_comm b]
    have hwb : w⁻¹ * b ∈ localCongruenceSubgroup K v.asIdeal k := by
      apply Subgroup.subset_closure
      refine ⟨m * r2, (d : 𝓞 K) * r1, ?_, ?_, ?_, ?_⟩
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hm hRepDNotMem
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hd hr1
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, Units.val_mk0]
        push_cast
        have hcFst := hc.1
        have hcSnd := hc.2
        field_simp
        linear_combination hBDCastEqM
      · have e : m * r2 - (d : 𝓞 K) * r1 = m * (r2 - (d : 𝓞 K)) - (d : 𝓞 K) * (r1 - m) := by ring
        rw [e]
        exact hILeIdealPow (sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1))
    have hgoal : (piUnit ^ (i.toNat : ℕ) * w)⁻¹ * a = (w⁻¹ * b) * (piUnit ^ q) ^ n := by
      rw [ha]
      group
    rw [hgoal]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hwb)
      (Subgroup.mem_sup_right (pow_finrank_mem_normSubgroup (piUnit ^ q)))
  have : Finite (Kˣ ⧸ (localCongruenceSubgroup K v.asIdeal k ⊔ normSubgroup K M)) := Finite.of_surjective g hg
  exact Subgroup.index_ne_zero_of_finite

theorem higherUnits_sup_index_le (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (H : Subgroup (v.adicCompletion K)ˣ)
    (hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ H) :
    (higherUnitSubgroup K v k ⊔ H).index ≤ localUnitNormIndex K M v.asIdeal k ∧ localUnitNormIndex K M v.asIdeal k ≠ 0 := by
  classical
  have hφ : Function.Surjective ((QuotientGroup.mk' (higherUnitSubgroup K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))) := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨a, ha⟩ := exists_global_unit_approx v k x
    refine ⟨a, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact Subgroup.mem_sup_left ha
  have hle : localCongruenceSubgroup K v.asIdeal k ⊔ normSubgroup K M ≤ ((QuotientGroup.mk' (higherUnitSubgroup K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker := by
    rw [sup_le_iff]
    constructor
    · intro a ha
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (congruenceSubgroup_le_comap_higherUnits v k ha)
    · rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_right (hH y)
  have hQuotientComp : ((QuotientGroup.mk' (higherUnitSubgroup K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker.index =
      (higherUnitSubgroup K v k ⊔ H).index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top]
    rfl
  have hLocalAux := localIndex_ne_zero (M := M) v k
  refine ⟨?_, hLocalAux⟩
  rw [← hQuotientComp]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hLocalAux) (Subgroup.index_dvd_of_le hle)

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
