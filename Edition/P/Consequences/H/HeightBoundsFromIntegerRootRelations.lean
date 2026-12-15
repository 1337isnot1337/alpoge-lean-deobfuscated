/- Reading edition
Bounds roots after multiplication by leading coefficients at each place and combines these
estimates to control the logarithmic height of a tuple.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

private lemma leading_coeff_mul_pow_eq_neg_sum_of_root {F : Type*} [Field F] {p : Polynomial F} {a : F}
    (ha : p.eval a = 0) :
    p.leadingCoeff * a ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at ha
  linear_combination ha

private lemma abs_leading_mul_root_le_coeff_sum2 {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0) :
    v (p.leadingCoeff * a) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
  have hValSumNonneg : 0 ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) :=
    Finset.sum_nonneg fun k _ ↦ v.nonneg _
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, map_mul]
  have hc0 := v.nonneg p.leadingCoeff
  rcases le_or_gt (v a) 1 with h1 | h1
  · nlinarith [v.nonneg a]
  have hd := Polynomial.natDegree_pos_of_eval₂_root hp (RingHom.id F) ha fun _ h ↦ h
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤
      (∑ k ∈ Finset.range p.natDegree, v (p.coeff k)) * v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [leading_coeff_mul_pow_eq_neg_sum_of_root ha, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k * a ^ k) := v.sum_le _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) * v a ^ (p.natDegree - 1) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.mp hk; omega)) (v.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  have he : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hPowPos18 : 0 < v a ^ (p.natDegree - 1) := by positivity
  rw [he, ← mul_assoc] at hsum
  have := le_of_mul_le_mul_right hsum hPowPos18
  linarith

private lemma abs_leading_coeff_mul_root_le_one {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (hWitness : IsNonarchimedean v) {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0)
    (hcoeff : ∀ k, v (p.coeff k) ≤ 1) :
    v (p.leadingCoeff * a) ≤ 1 := by
  have hc1 : v p.leadingCoeff ≤ 1 := by simpa [Polynomial.coeff_natDegree] using hcoeff p.natDegree
  have hc0 := v.nonneg p.leadingCoeff
  rw [map_mul]
  rcases le_or_gt (v a) 1 with h1 | h1
  · nlinarith [v.nonneg a]
  have hd := Polynomial.natDegree_pos_of_eval₂_root hp (RingHom.id F) ha fun _ h ↦ h
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤ v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [leading_coeff_mul_pow_eq_neg_sum_of_root ha, AbsoluteValue.map_neg]
      _ ≤ ⨆ k : Finset.range p.natDegree, v (p.coeff k * a ^ (k : ℕ)) := hWitness.apply_sum_le
      _ ≤ _ := by
          have : Nonempty (Finset.range p.natDegree) := ⟨⟨0, Finset.mem_range.mpr hd⟩⟩
          refine ciSup_le fun k ↦ ?_
          have hk := Finset.mem_range.mp k.2
          rw [map_mul, map_pow, ← one_mul (v a ^ (p.natDegree - 1))]
          exact mul_le_mul (hcoeff k) (pow_le_pow_right₀ h1.le (by omega)) (by positivity)
            zero_le_one
  have he : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hPowPos18 : 0 < v a ^ (p.natDegree - 1) := by positivity
  rw [he, ← mul_assoc] at hsum
  exact le_of_mul_le_mul_right (by simpa using hsum) hPowPos18

lemma exists_int_annihilator_coeff_sum_le {F : Type} [Field F] {g : ℕ} {a : F} {p : MvPolynomial Unit ℤ}
    (hp : p ≠ 0) (hb : Bounded2 g p) (ha : aeval (fun _ => a) p = 0) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval a q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ g := by
  classical
  refine ⟨uniqueAlgEquiv ℤ Unit p, (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hp, ?_, ?_⟩
  · rw [Polynomial.aeval_def, eval₂_uniqueAlgEquiv (a := fun _ ↦ a), ← MvPolynomial.aeval_def]
    exact ha
  · calc ∑ k ∈ Finset.range _, ((uniqueAlgEquiv ℤ Unit p).coeff k).natAbs
          = ∑ s ∈ (Finset.range _).image (Finsupp.single ()), (p.coeff s).natAbs := by
            rw [Finset.sum_image fun k _ k' _ hk ↦ Finsupp.single_injective () hk]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_uniqueAlgEquiv]
      _ ≤ ∑ s ∈ p.support, (p.coeff s).natAbs :=
            Finset.sum_le_sum_of_ne_zero fun s _ hs ↦
              mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, Int.natAbs_zero])
      _ ≤ 2 ^ g := hb.2

lemma leading_coeff_and_root_abs_bounds {F : Type*} [Field F] [CharZero F] {q : Polynomial ℤ} (hq : q ≠ 0)
    {a : F} (ha : Polynomial.aeval a q = 0) {B : ℝ}
    (hB : ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k).natAbs : ℝ) ≤ B)
    (v : AbsoluteValue F ℝ) :
    (v ((q.leadingCoeff : F) * a) ≤ B ∧ v (q.leadingCoeff : F) ≤ B) ∧
      (IsNonarchimedean v → v ((q.leadingCoeff : F) * a) ≤ 1 ∧ v (q.leadingCoeff : F) ≤ 1) := by
  set p := q.map (algebraMap ℤ F) with hpMap
  have hinj : Function.Injective (algebraMap ℤ F) := RingHom.injective_int _
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hq
  have hpa : p.eval a = 0 := by rw [hpMap, Polynomial.eval_map_algebraMap, ha]
  have hNatDegEq : p.natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective hinj q
  have hcoeff : ∀ k, p.coeff k = (q.coeff k : F) := fun k ↦ by simp [hpMap]
  have hlc : p.leadingCoeff = (q.leadingCoeff : F) := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hNatDegEq, hcoeff]
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) ≤ B := by
    rw [hNatDegEq]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hB
    rw [hcoeff, ← v.apply_natAbs_eq]
    exact v.apply_nat_le_self _
  have hc : v p.leadingCoeff ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range p.natDegree) ↦ v.nonneg (p.coeff k)
    linarith
  rw [← hlc]
  refine ⟨⟨(abs_leading_mul_root_le_coeff_sum2 v hp hpa).trans hsum, hc.trans hsum⟩, fun hWitness ↦ ?_⟩
  have h1 : ∀ k, v (p.coeff k) ≤ 1 := fun k ↦ by
    rw [hcoeff]
    exact hWitness.apply_intCast_le_one (by simp) v.map_one (fun b ↦ v.map_neg b)
  exact ⟨abs_leading_coeff_mul_root_le_one hWitness hp hpa h1,
    by simpa [Polynomial.coeff_natDegree] using h1 p.natDegree⟩

open AdmissibleAbsValues in
lemma logHeight_le_of_bounded_annihilators {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    {x : ι → F} {g : ℕ} (hAlgebraic34 : ∀ l, ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval (x l) q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ g) :
    logHeight x ≤ (Fintype.card ι * g : ℕ) * Module.finrank ℚ F := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, logHeight_zero]
    positivity
  obtain ⟨i0, -⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨i0⟩
  choose q hqNe19 hRoot35 hqAux3 using hAlgebraic34
  set B : ℝ := 2 ^ g with hBDef
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  let c : ι → F := fun l ↦ ((q l).leadingCoeff : F)
  have hc : ∀ l, c l ≠ 0 := fun l ↦
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hqNe19 l))
  have hCoeffBound := fun l ↦
    leading_coeff_and_root_abs_bounds (hqNe19 l) (hRoot35 l) (B := B) (by rw [hBDef]; exact_mod_cast hqAux3 l)
  set C := ∏ l, c l
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hc l
  have hsplit : ∀ (v : AbsoluteValue F ℝ) i,
      v ((C • x) i) = v (c i * x i) * ∏ l ∈ Finset.univ.erase i, v (c l) := by
    intro v i
    have hProdSplit : C = c i * ∏ l ∈ Finset.univ.erase i, c l :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)).symm
    rw [Pi.smul_apply, smul_eq_mul, hProdSplit, ← map_prod, ← map_mul]
    congr 1
    ring
  have hA : ∀ v : AbsoluteValue F ℝ, ⨆ i, v ((C • x) i) ≤ B ^ Fintype.card ι := by
    intro v
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    calc _ ≤ B * ∏ l ∈ Finset.univ.erase i, B :=
          mul_le_mul (hCoeffBound i v).1.1
            (Finset.prod_le_prod₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ (hCoeffBound l v).1.2)
            (Finset.prod_nonneg fun l _ ↦ v.nonneg _) (by positivity)
      _ = B ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  have hNormLe52 : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v ((C • x) i) ≤ 1 := by
    intro v hWitness
    have hNonarch := isNonarchimedean v hWitness
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    exact (mul_le_mul ((hCoeffBound i v).2 hNonarch).1
      (Finset.prod_le_one₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ ((hCoeffBound l v).2 hNonarch).2)
      (Finset.prod_nonneg fun l _ ↦ v.nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfin : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val ((C • x) i) ≤ 1 := by
    by_cases hf :
        Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val ((C • x) i)
    · rw [finprod_eq_prod _ hf]
      exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ ↦ hNormLe52 v.val v.prop
    · rw [finprod_of_infinite_mulSupport hf]
  have hmul : mulHeight x ≤ (B ^ Fintype.card ι) ^ totalWeight F := by
    rw [← mulHeight_smul_eq_mulHeight x hC, Height.mulHeight_eq (smul_ne_zero hC hx0)]
    calc _ ≤ (archAbsVal.map fun _ ↦ B ^ Fintype.card ι).prod * 1 :=
          mul_le_mul
            (Multiset.prod_map_le_prod_map₀ _ _
              (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ hA v)
            hfin (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (Multiset.prod_map_nonneg fun v _ ↦ by positivity)
      _ = _ := by rw [mul_one, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hLogLe := Real.log_le_log (mulHeight_pos x) hmul
  rw [hBDef, Real.log_pow, Real.log_pow, Real.log_pow, totalWeight_eq_finrank] at hLogLe
  have hLogTwoLe : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  rw [logHeight_eq_log_mulHeight]
  refine hLogLe.trans ?_
  calc _ = ((Module.finrank ℚ F : ℝ) * Fintype.card ι * g) * Real.log 2 := by ring
    _ ≤ ((Module.finrank ℚ F : ℝ) * Fintype.card ι * g) * 1 :=
        mul_le_mul_of_nonneg_left hLogTwoLe (by positivity)
    _ = _ := by push_cast; ring

end Vojta

end ArithmeticResults.GeneratedCotangent2
