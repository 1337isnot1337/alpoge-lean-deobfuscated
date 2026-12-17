/- Reading edition
Proves the rational place facts by expressing logarithms of p-adic norms through
factorizations of numerator and denominator and summing over prime factors.
-/

import P.ExplicitBounds.R.RationalPlacesProductFormula

section

noncomputable section
namespace ArithBounds.RationalHeights.RationalPlaces.KernelLocalData

private lemma factorization_eq_zero_of_not_mem {m p : ℕ} (h : p ∉ m.primeFactors) :
    m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma sum_factorization_mul_log_eq_log {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [factorization_eq_zero_of_not_mem hp]).symm

private lemma log_padic_norm_eq (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (ratPlaceAbs (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [ratPlaceAbs, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat_def, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

end ArithBounds.RationalHeights.RationalPlaces.KernelLocalData

namespace ArithBounds.RationalHeights.RationalPlaces
open KernelLocalData

theorem rational_places_facts_holds : rationalPlacesFacts := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [stageFactor, ratPlaceAbs]
    | some q => simp [stageFactor, ratPlaceAbs]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [stageFactor, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with hnDef
    set d := x.den with hdDef
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with hSDef
    set T : Finset Nat.Primes := S.subtype Nat.Prime with hTDef2
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have hDenPrimeSub : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log
        p with hgDef2
    have hsome : ∀ q : Nat.Primes, Real.log (ratPlaceAbs (some q) x) = g q := fun q => log_padic_norm_eq q hx
    have hLogEq : Real.log (ratPlaceAbs none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by
        rw [hnDef, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [ratPlaceAbs, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have hSumReindex : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [hTDef2]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have hGZero : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [hgDef2, factorization_eq_zero_of_not_mem (fun h => hp (hnS h)),
        factorization_eq_zero_of_not_mem (fun h => hp (hDenPrimeSub h))]
    have hsupp : (Function.support fun w => Real.log (ratPlaceAbs w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, hTDef2]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (hGZero q h)))
    have hSupport : (Function.support fun w => |Real.log (ratPlaceAbs w x)|) ⊆ ↑(Finset.insertNone T) :=
        fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, hLogEq]
      simp_rw [hsome]
      rw [hSumReindex g, hgDef2]
      simp only [sub_mul, Finset.sum_sub_distrib, sum_factorization_mul_log_eq_log hnS,
          sum_factorization_mul_log_eq_log hDenPrimeSub]
      ring
    · rw [finsum_eq_sum_of_support_subset _ hSupport, Finset.sum_insertNone, hLogEq]
      simp_rw [hsome]
      rw [hSumReindex fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← sum_factorization_mul_log_eq_log hDenPrimeSub, ← sum_factorization_mul_log_eq_log hnS,
            ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [hgDef2, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have hHtEq : StatementData.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [hnDef, hdDef, StatementData.ht, Module.finrank_self, Nat.cast_one, div_one,
          Rat.logHeight₁_eq_log_max, Nat.cast_max]
      have hn1 : Real.log n ≤ StatementData.ht x := by
        rw [hHtEq]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have hLogDLe : Real.log d ≤ StatementData.ht x := by
        rw [hHtEq]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end ArithBounds.RationalHeights.RationalPlaces
