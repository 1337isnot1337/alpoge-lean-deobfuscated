/- Reading edition
Develops basic properties of adic counts of principal fractional ideals, nonnegativity,
additivity and power membership, and shows the level-zero local congruence subgroup
consists of elements with zero count.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma count_spanSingleton_eq_count_span {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma count_spanSingleton_integer_nonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [count_spanSingleton_eq_count_span]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma mem_pow_iff_le_count {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have hSpanNeZero : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [count_spanSingleton_eq_count_span, FractionalIdeal.count_coe F v hSpanNeZero, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hSpanNeZero) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma count_spanSingleton_mul {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma count_spanSingleton_eq_zero_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := mem_pow_iff_le_count v 1 x hx
  rw [pow_one] at h1
  have h0 := count_spanSingleton_integer_nonneg v x
  rw [h1]
  push_cast
  omega

theorem mem_localCongruenceSubgroup_zero_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ localCongruenceSubgroup F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have hNeZeroOfNotMem : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have hCastNeZero : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := count_spanSingleton_mul v (b : F) (y : F) b.ne_zero (hCastNeZero y (hNeZeroOfNotMem y hy))
      rw [hxy, (count_spanSingleton_eq_zero_iff v x (hNeZeroOfNotMem x hx)).mpr hx,
        (count_spanSingleton_eq_zero_iff v y (hNeZeroOfNotMem y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, count_spanSingleton_mul v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have hDNeZero : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hCastDNeZero : (d : F) ≠ 0 := hCastNeZero d hDNeZero
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have hnNeZero : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero hCastDNeZero this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (count_spanSingleton_integer_nonneg v d)).symm⟩
    have hCountSpanNEq : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, count_spanSingleton_mul v _ _ a.ne_zero hCastDNeZero, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (mem_pow_iff_le_count v e d hDNeZero).mpr he.ge
    have hDNotMemSuccPow : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (mem_pow_iff_le_count v (e + 1) d hDNeZero).mp h'
      rw [he] at this
      push_cast at this
      omega
    have hNMemPow : n ∈ v.asIdeal ^ e := (mem_pow_iff_le_count v e n hnNeZero).mpr hCountSpanNEq.ge
    obtain ⟨J, hSpanFactor⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply hDNotMemSuccPow
      rw [← Ideal.dvd_span_singleton, hSpanFactor, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, hYMemJ, hYNotMemIdeal⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := hSpanFactor ▸ Ideal.mul_mem_mul hNMemPow hYMemJ
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ hCastDNeZero
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := hNeZeroOfNotMem y hYNotMemIdeal
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (hCastNeZero y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← count_spanSingleton_eq_zero_iff v x hx0, ← hay, count_spanSingleton_mul v _ _ a.ne_zero (hCastNeZero y hy0), h,
        (count_spanSingleton_eq_zero_iff v y hy0).mpr hYNotMemIdeal, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, hYNotMemIdeal, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
