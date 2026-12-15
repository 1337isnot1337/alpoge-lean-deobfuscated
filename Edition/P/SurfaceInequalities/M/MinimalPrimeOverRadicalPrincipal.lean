/- Reading edition
Shows that localizing a Noetherian domain at a minimal prime over a radical principal
ideal (π) gives a discrete valuation ring in which every nonzero fraction is a power of π
times a unit.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace minimal_prime_valuation

variable {K : Type} [Field K] {B : Subring K}

abbrev localizationAt [IsFractionRing B K] (p : Ideal B) [p.IsPrime] : Subalgebra B K :=
  Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors

instance localizationAtPrime_isLocalRing [IsFractionRing B K] (p : Ideal B) [p.IsPrime] :
    IsLocalRing (localizationAt (K := K) p) :=
  IsLocalization.AtPrime.isLocalRing _ p

theorem mem_localization_at_iff_exists_div [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (f : K) :
    f ∈ localizationAt (K := K) p ↔ ∃ a s : B, s ∉ p ∧ f = a / s := by
  show (∃ (a s : B) (_ : s ∈ p.primeCompl), f = algebraMap B K a * (algebraMap B K s)⁻¹) ↔ _
  simp only [Ideal.mem_primeCompl_iff, div_eq_mul_inv, exists_prop]
  rfl

theorem coe_ne_zero_of_not_mem_prime3 (p : Ideal B) {s : B} (hs : s ∉ p) : (s : K) ≠ 0 := by
  intro h
  exact hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)


theorem maximal_ideal_eq_span_of_minimal_prime [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B)
    (hRadical11 : (Ideal.span {π}).IsRadical) (hp : p ∈ (Ideal.span {π}).minimalPrimes) :
    IsLocalRing.maximalIdeal (localizationAt (K := K) p) = Ideal.span {algebraMap B (localizationAt (K := K) p) π} := by
  set S := localizationAt (K := K) p
  have hπp : π ∈ p := hp.1.2 (Ideal.mem_span_singleton_self π)
  apply le_antisymm
  · intro x hx
    have hxr : x ∈ (Ideal.span {algebraMap B S π}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro J ⟨hJMem, hJSpec⟩
      have hc : Ideal.comap (algebraMap B S) J = p := by
        apply le_antisymm
        · rw [← IsLocalization.AtPrime.under_maximalIdeal S p]
          exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hJSpec.ne_top)
        · refine hp.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            exact hJMem (Ideal.mem_span_singleton_self _)
          · rw [← IsLocalization.AtPrime.under_maximalIdeal S p]
            exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hJSpec.ne_top)
      have hJ' : J = IsLocalRing.maximalIdeal S := by
        rw [← IsLocalization.map_under p.primeCompl S J]
        change Ideal.map _ (Ideal.comap (algebraMap B S) J) = _
        rw [hc, IsLocalization.AtPrime.map_eq_maximalIdeal]
      exact hJ' ▸ hx
    obtain ⟨n, hn⟩ := hxr
    have hn1 : x ^ (n + 1) ∈ Ideal.span {algebraMap B S π} := by
      rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn1
    obtain ⟨a, s, hs, hxa⟩ := (mem_localization_at_iff_exists_div p (x : K)).mp x.2
    obtain ⟨b, t, ht, hyb⟩ := (mem_localization_at_iff_exists_div p (y : K)).mp y.2
    have hs0 := coe_ne_zero_of_not_mem_prime3 (K := K) p hs
    have hPow := coe_ne_zero_of_not_mem_prime3 (K := K) p ht
    have hxPow : (x : K) ^ (n + 1) = (y : K) * algebraMap B K π := by
      have := congrArg (fun z : S => (z : K)) hy
      simpa using this.symm
    rw [show algebraMap B K π = (π : K) from rfl] at hxPow
    rw [hxa, hyb] at hxPow
    have hB : (a * t) ^ (n + 1) = π * (b * s ^ (n + 1) * t ^ n) := by
      apply Subtype.ext
      push_cast
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hs0)] at hxPow
      have h2 : (a : K) ^ (n + 1) * t = b * π * s ^ (n + 1) := by
        rw [hxPow]; field_simp
      linear_combination (t : K) ^ n * h2
    have hat : a * t ∈ Ideal.span {π} := hRadical11 ⟨n + 1, hB ▸ Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton_self π)⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hat
    have hst : s * t ∉ p := fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs ht
    refine Ideal.mem_span_singleton'.mpr ⟨⟨(c : K) / ((s * t : B) : K),
      (mem_localization_at_iff_exists_div p _).mpr ⟨c, s * t, hst, rfl⟩⟩, Subtype.ext ?_⟩
    have hatEq : (a : K) * t = c * π := by
      have := congrArg (fun z : B => (z : K)) hc
      push_cast at this; exact this.symm
    simp only [Subalgebra.coe_mul, hxa]
    show (c : K) / ((s * t : B) : K) * π = a / s
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hs0 hPow) hs0]
    linear_combination -(s : K) * hatEq
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p π).mpr hπp

theorem is_dvr_of_minimal_prime_radical_span [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B) (hB : IsNoetherianRing B)
    (hπ : π ≠ 0) (hRadical11 : (Ideal.span {π}).IsRadical) (hp : p ∈ (Ideal.span {π}).minimalPrimes) :
    IsDiscreteValuationRing (localizationAt (K := K) p) := by
  set S := localizationAt (K := K) p
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing p.primeCompl S hB
  have hϖ : algebraMap B S π ≠ 0 := by
    intro h
    apply hπ
    have := congrArg (fun z : S => (z : K)) h
    exact Subtype.ext (by simpa using this)
  have hNotField : ¬ IsField S := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, maximal_ideal_eq_span_of_minimal_prime p π hRadical11 hp]
    simpa using hϖ
  have hPrincipal : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨⟨_, maximal_ideal_eq_span_of_minimal_prime p π hRadical11 hp⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S hNotField).out 1 5).mpr hPrincipal

theorem exists_pow_uniformizer_div_mem [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B)
    (hB : IsNoetherianRing B) (hπ : π ≠ 0) (hRadical11 : (Ideal.span {π}).IsRadical)
    (hp : p ∈ (Ideal.span {π}).minimalPrimes) (f : K) (hf : f ≠ 0) :
    ∃ k : ℤ, f / (π : K) ^ k ∈ localizationAt (K := K) p ∧ (f / (π : K) ^ k)⁻¹ ∈ localizationAt (K := K) p := by
  set S := localizationAt (K := K) p
  have := is_dvr_of_minimal_prime_radical_span p π hB hπ hRadical11 hp
  have hirr : Irreducible (algebraMap B S π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximal_ideal_eq_span_of_minimal_prime p π hRadical11 hp)
  have hPiNeZero6 : (π : K) ≠ 0 := fun h => hπ (Subtype.ext h)
  have key : ∀ a : B, a ≠ 0 → ∃ (n : ℕ) (u : S) (w : S),
      (a : K) = (u : K) * (π : K) ^ n ∧ (u : K) * (w : K) = 1 := by
    intro a ha
    have ha' : algebraMap B S a ≠ 0 := by
      intro h
      apply ha
      have := congrArg (fun z : S => (z : K)) h
      exact Subtype.ext (by simpa using this)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    refine ⟨n, (u : S), ((u⁻¹ : Sˣ) : S), ?_, ?_⟩
    · have := congrArg (fun z : S => (z : K)) hu
      simp at this
      rw [show algebraMap B K a = (a : K) from rfl,
        show algebraMap B K π = (π : K) from rfl] at this
      exact this
    · have := congrArg (fun z : S => (z : K)) u.mul_inv
      push_cast at this
      exact this
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) f
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨m, u, u', hu, hu1⟩ := key a ha0
  obtain ⟨n, w, w', hw, hw1⟩ := key b hbNeZero
  have hwK : (w : K) ≠ 0 := left_ne_zero_of_mul_eq_one hw1
  have huNeZero : (u : K) ≠ 0 := left_ne_zero_of_mul_eq_one hu1
  have hw' : (w' : K) = (w : K)⁻¹ := eq_inv_of_mul_eq_one_right hw1
  have hu' : (u' : K) = (u : K)⁻¹ := eq_inv_of_mul_eq_one_right hu1
  have e1 : algebraMap B K a / algebraMap B K b / (π : K) ^ ((m : ℤ) - n) = ((u * w' : S) : K) := by
    rw [show algebraMap B K a = (a : K) from rfl, show algebraMap B K b = (b : K) from rfl,
      hu, hw, zpow_sub₀ hPiNeZero6, zpow_natCast, zpow_natCast, Subalgebra.coe_mul, hw']
    field_simp
  refine ⟨(m : ℤ) - n, ?_, ?_⟩
  · rw [e1]; exact Subtype.mem _
  · rw [e1]
    have e2 : ((u * w' : S) : K)⁻¹ = ((w * u' : S) : K) := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hw', hu']
      field_simp
    rw [e2]; exact Subtype.mem _

end minimal_prime_valuation

theorem minimal_prime_valuation : MinimalPrimeValuationStatement := by
  intro K _ B π p hB hK hπ hRadical11 hp
  have : p.IsPrime := hp.1.1
  set S := minimal_prime_valuation.localizationAt (K := K) p
  have : IsDiscreteValuationRing S := minimal_prime_valuation.is_dvr_of_minimal_prime_radical_span p π hB hπ hRadical11 hp
  let W : ValuationSubring K :=
    { S.toSubring with
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger S x with ⟨y, hy⟩ | ⟨y, hy⟩
        · left; rw [← hy]; exact y.2
        · right; rw [← hy]; exact y.2 }
  have hmem : ∀ f, f ∈ W ↔ f ∈ S := fun f => Iff.rfl
  have hπp : π ∈ p := hp.1.2 (Ideal.mem_span_singleton_self π)
  have hPiNeZero6 : (π : K) ≠ 0 := fun h => hπ (Subtype.ext h)
  have hnon : ∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p := by
    intro a
    rw [ValuationSubring.mem_nonunits_iff_or]
    constructor
    · rintro (h | h)
      · have : a = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem
      · by_contra hap
        apply h
        rw [hmem, minimal_prime_valuation.mem_localization_at_iff_exists_div]
        exact ⟨1, a, hap, by rw [OneMemClass.coe_one, one_div]⟩
    · intro hap
      by_cases ha : (a : K) = 0
      · left; exact ha
      · right
        intro hinv
        rw [hmem, minimal_prime_valuation.mem_localization_at_iff_exists_div] at hinv
        obtain ⟨c, s, hs, hcs⟩ := hinv
        apply hs
        have hs0 := minimal_prime_valuation.coe_ne_zero_of_not_mem_prime3 (K := K) p hs
        rw [eq_div_iff hs0] at hcs
        have : s = a * c := Subtype.ext (by
          push_cast
          rw [← hcs, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
        rw [this]; exact p.mul_mem_right c hap
  have hUnitPow : ∀ f : K, f ≠ 0 → ∃ k : ℤ, f / (π : K) ^ k ∈ W ∧ (f / (π : K) ^ k)⁻¹ ∈ W :=
    fun f hf => minimal_prime_valuation.exists_pow_uniformizer_div_mem p π hB hπ hRadical11 hp f hf
  have hPiMem : (π : K) ∈ W := (hmem _).mpr (S.algebraMap_mem π)
  refine ⟨W, fun f => (hmem f).trans (minimal_prime_valuation.mem_localization_at_iff_exists_div p f), hnon, ?_, ?_⟩
  · intro f hf
    obtain ⟨k, h1, h2⟩ := hUnitPow f hf
    have hx0 : f / (π : K) ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ hPiNeZero6)
    have hu : IsUnit (⟨_, h1⟩ : W) :=
      isUnit_iff_exists_inv.mpr ⟨⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
    exact ⟨k, (W.valuation_eq_one_iff _).mp hu⟩
  · have hPiInv : (π : K)⁻¹ ∉ W := by
      have := (hnon π).mpr hπp
      rw [ValuationSubring.mem_nonunits_iff_or] at this
      exact this.resolve_left hPiNeZero6
    refine ⟨fun h => hPiInv (by rw [h]; exact ValuationSubring.mem_top _), fun W' hW' => ?_⟩
    obtain ⟨x, hxMem, hxW⟩ := SetLike.exists_of_lt hW'
    have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
    obtain ⟨k, h1, h2⟩ := hUnitPow x hx0
    have hk : k < 0 := by
      by_contra hk
      replace hk := not_lt.mp hk
      apply hxW
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have e : x = x / (π : K) ^ (m : ℤ) * (π : K) ^ m := by
        rw [zpow_natCast]; field_simp
      rw [e]; exact mul_mem h1 (pow_mem hPiMem m)
    have hpk : (π : K) ^ k ∈ W' := by
      have e : (π : K) ^ k = x * (x / (π : K) ^ k)⁻¹ := by
        have : (π : K) ^ k ≠ 0 := zpow_ne_zero _ hPiNeZero6
        field_simp
      rw [e]; exact mul_mem hxMem (hW'.le h2)
    have hPiInvMem : (π : K)⁻¹ ∈ W' := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
      have e : (π : K)⁻¹ = (π : K) ^ k * (π : K) ^ m := by
        rw [← zpow_natCast, ← hm, ← zpow_add₀ hPiNeZero6, show k + (-k - 1) = -1 by ring, zpow_neg_one]
      rw [e]; exact mul_mem hpk (pow_mem (hW'.le hPiMem) m)
    have hPiPowMem : ∀ j : ℤ, (π : K) ^ j ∈ W' := by
      intro j
      cases j with
      | ofNat m => simpa using pow_mem (hW'.le hPiMem) m
      | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hPiInvMem _
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = 0
    · rw [hy]; exact W'.zero_mem
    obtain ⟨j, h1, _⟩ := hUnitPow y hy
    have e : y = y / (π : K) ^ j * (π : K) ^ j := by
      have : (π : K) ^ j ≠ 0 := zpow_ne_zero _ hPiNeZero6
      field_simp
    rw [e]; exact mul_mem (hW'.le h1) (hPiPowMem j)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
