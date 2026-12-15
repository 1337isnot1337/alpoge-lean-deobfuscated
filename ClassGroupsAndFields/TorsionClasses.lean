import ClassGroupsAndFields.Basic

/-!
# Class-group torsion from power classes

Reading edition of project 11, `P.M99130` (lines 14–80) and `P.M04926` (lines 11–24).
For each class `c` with `c ^ l = 1`, choose an integral ideal `rep c` and a generator `gen l c`
of its `l`th power. These generators have `l`th power valuations away from the discriminant
and are distinct modulo `l`th powers. The power-class count with `m = |disc K|` therefore bounds
the `l`-torsion of the class group.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

namespace TorsionClasses

open NumberField Module IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M99130 · line 14
def rep (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective c).choose

-- Project 11 · P.M99130 · lines 16–17
theorem mk0_rep (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (rep c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

-- Project 11 · P.M99130 · lines 19–24
theorem rep_pow_isPrincipal {l : ℕ} (c : ClassGroup (𝓞 K)) (hc : c ^ l = 1) :
    ((rep c : Ideal (𝓞 K)) ^ l).IsPrincipal := by
  have hmem : (rep c : Ideal (𝓞 K)) ^ l ∈ (Ideal (𝓞 K))⁰ := pow_mem (rep c).2 l
  rw [← ClassGroup.mk0_eq_one_iff hmem]
  have h : (⟨_, hmem⟩ : (Ideal (𝓞 K))⁰) = rep c ^ l := Subtype.ext (SubmonoidClass.coe_pow _ _).symm
  rw [h, map_pow, mk0_rep, hc]

-- Project 11 · P.M99130 · lines 26–27
def gen (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) : 𝓞 K :=
  (Submodule.IsPrincipal.principal (self := rep_pow_isPrincipal c.1 c.2) _).choose

-- Project 11 · P.M99130 · lines 29–31
theorem rep_pow_eq_span_gen (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) :
    (rep c.1 : Ideal (𝓞 K)) ^ l = Ideal.span {gen l c} :=
  (Submodule.IsPrincipal.principal (self := rep_pow_isPrincipal c.1 c.2) _).choose_spec

-- Project 11 · P.M99130 · lines 33–37
theorem gen_ne_zero (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) : gen l c ≠ 0 := by
  intro h
  have hmem : (rep c.1 : Ideal (𝓞 K)) ^ l ∈ (Ideal (𝓞 K))⁰ := pow_mem (rep c.1).2 l
  rw [rep_pow_eq_span_gen, h, Ideal.span_singleton_eq_bot.mpr rfl] at hmem
  exact nonZeroDivisors.ne_zero hmem rfl

-- Project 11 · P.M99130 · lines 39–53
theorem gen_hasPowerValuationsAwayFrom (m l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) :
    HasPowerValuationsAwayFrom m l (algebraMap (𝓞 K) K (gen l c)) := by
  intro w _
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  set k := (Associates.mk w.asIdeal).count (Associates.mk (rep c.1 : Ideal (𝓞 K))).factors
  refine ⟨π ^ k, ?_⟩
  have hI : Associates.mk (rep c.1 : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero (rep c.1).2)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ (gen_ne_zero l c), ← rep_pow_eq_span_gen, Associates.mk_pow,
    Associates.count_pow hI w.associates_irreducible, map_pow, hπ, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

-- Project 11 · P.M99130 · lines 55–80
theorem eq_of_gen_eq_mul_pow (l : ℕ) (hl : 0 < l) (i j : {c : ClassGroup (𝓞 K) // c ^ l = 1})
    (h : ∃ y : K, algebraMap (𝓞 K) K (gen l i) = algebraMap (𝓞 K) K (gen l j) * y ^ l) : i = j := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
  have he : gen l i * s ^ l = gen l j * b ^ l := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simp only [map_mul, map_pow, hy, div_pow]
    field_simp
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne', mul_zero] at he
    exact mul_ne_zero (gen_ne_zero l i) (pow_ne_zero l hs0) he
  have hpow : ((rep i.1 : Ideal (𝓞 K)) * Ideal.span {s}) ^ l =
      ((rep j.1 : Ideal (𝓞 K)) * Ideal.span {b}) ^ l := by
    rw [mul_pow, mul_pow, rep_pow_eq_span_gen, rep_pow_eq_span_gen, Ideal.span_singleton_pow,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, he]
  have heq : (rep i.1 : Ideal (𝓞 K)) * Ideal.span {s} = (rep j.1 : Ideal (𝓞 K)) * Ideal.span {b} :=
    dvd_antisymm ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp hpow.dvd)
        ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp hpow.symm.dvd)
  have hc : ClassGroup.mk0 (rep i.1) = ClassGroup.mk0 (rep j.1) :=
    ClassGroup.mk0_eq_mk0_iff.mpr ⟨s, b, hs0, hb0, by rw [mul_comm, heq, mul_comm]⟩
  rw [mk0_rep, mk0_rep] at hc
  exact Subtype.ext hc

end TorsionClasses

open NumberField Module

-- Project 11 · P.M04926 · lines 11–24
theorem classGroupTorsion_of_powerClass : ClassGroupTorsionOfPowerClass := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (TorsionClasses.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using TorsionClasses.gen_ne_zero l c,
        TorsionClasses.gen_hasPowerValuationsAwayFrom _ l c⟩)
    (fun i j h => TorsionClasses.eq_of_gen_eq_mul_pow l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ClassGroupsAndFieldsReading
