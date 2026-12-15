/- Reading edition
Defines the subring of Laurent series with integral and off-constant small coefficients,
studies weight-scaled relation polynomials under coefficient maps, and proves pair
relation coefficients are integral and mostly small.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.SmallCoefficientRelations

variable {L : Type} [Field L]

def smallCoefficientSubring (O : ValuationSubring L) : Subring L⸨X⸩ where
  carrier := {p | (∀ n, O.valuation (p.coeff n) ≤ 1) ∧ ∀ n, n ≠ 0 → O.valuation (p.coeff n) < 1}
  mul_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hqCoeffLe, hqCoeffLt⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_le _ fun idxPair4 _ => ?_
      rw [map_mul]
      exact mul_le_one' (hp1 _) (hqCoeffLe _)
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_lt _ one_ne_zero fun idxPair4 hij => ?_
      have hsum : idxPair4.1 + idxPair4.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      rw [map_mul]
      by_cases hi : idxPair4.1 = 0
      · have hj : idxPair4.2 ≠ 0 := by rw [hi, zero_add] at hsum; rw [hsum]; exact hn
        calc _ ≤ 1 * O.valuation (q.coeff idxPair4.2) := mul_le_mul_left (hp1 _) _
          _ < 1 := by rw [one_mul];    exact hqCoeffLt _ hj
      · calc _ ≤ O.valuation (p.coeff idxPair4.1) * 1 := mul_le_mul_right (hqCoeffLe _) _
          _ < 1 := by rw [mul_one]; exact hp2 _ hi
  one_mem' := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_one]; split_ifs <;> simp
    · simp [HahnSeries.coeff_one, hn]
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hqCoeffLe, hqCoeffLt⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (hp1 n) (hqCoeffLe n))
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans_lt (max_lt (hp2 n hn) (hqCoeffLt n hn))
  zero_mem' := ⟨fun n => by simp, fun n _ => by simp⟩
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    exact ⟨fun n => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp1 n,
      fun n hn => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp2 n hn⟩

theorem single_mem_small_subring (O : ValuationSubring L) {n : ℤ} {c : L} (h1 : O.valuation c ≤ 1)
    (h2 : n ≠ 0 → O.valuation c < 1) : single n c ∈ smallCoefficientSubring O := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [HahnSeries.coeff_single]; split_ifs <;> simp [h1]
  · rw [HahnSeries.coeff_single]; split_ifs with h
    · exact h2 (h ▸ hk)
    · simp

theorem single_one_zpow (n : ℤ) : (single (1 : ℤ) (1 : L) : L⸨X⸩) ^ n = single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]; simp

theorem aeval_pair_eq_sum_support {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (u v : A) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![u, v] P = ∑ m ∈ P.support, algebraMap R A (P.coeff m) * (u ^ m 0 * v ^ m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem algebra_map_eq_constant3 {R : Type} [CommRing R] (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r :=
  (HahnSeries.algebraMap_apply' (Γ := ℤ) r).trans (by simp [HahnSeries.ofPowerSeries_C])

section WeightedIdeals

variable {R : Type} [CommRing R] (ι : L →+* R) (μ : Rˣ)

def mapSeriesRingHom : L⸨X⸩ →+* R⸨X⸩ where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem mapCoefficients_coeff (x : L⸨X⸩) (n : ℤ) : (mapSeriesRingHom ι x).coeff n = ι (x.coeff n) := rfl

def weightScaledPolynomial (a b : ℕ) (F : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ F.support, MvPolynomial.monomial m
    (ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R))

theorem weightScaledPolynomial_coeff (a b : ℕ) (F : MvPolynomial (Fin 2) L) (m : Fin 2 →₀ ℕ) :
    (weightScaledPolynomial ι μ a b F).coeff m =
      ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [weightScaledPolynomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

variable (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ (x : R⸨X⸩) (n : ℤ), (Φ x).coeff n = (μ ^ n : Rˣ) * x.coeff n)
include hΦ

theorem scaled_map_coeff (c : ℕ) (x : L⸨X⸩) (n : ℤ) :
    (HahnSeries.C ((μ ^ c : Rˣ) : R) * Φ (mapSeriesRingHom ι x)).coeff n =
      ((μ ^ ((c : ℤ) + n) : Rˣ) : R) * ι (x.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hΦ, mapCoefficients_coeff, smul_eq_mul, ← mul_assoc, zpow_add,
    zpow_natCast, Units.val_mul]

omit hΦ in
theorem aeval_weightedHomogeneous (a b : ℕ) (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) :
    MvPolynomial.aeval ![HahnSeries.C ((μ ^ a : Rˣ) : R) * Φ (mapSeriesRingHom ι y),
      HahnSeries.C ((μ ^ b : Rˣ) : R) * Φ (mapSeriesRingHom ι z)] (weightScaledPolynomial ι μ a b F) =
      HahnSeries.C ((μ ^ (a * b) : Rˣ) : R) * Φ (mapSeriesRingHom ι (MvPolynomial.aeval ![y, z] F)) := by
  rw [aeval_pair_eq_sum_support y z F, map_sum, map_sum, Finset.mul_sum, weightScaledPolynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  have halg : ∀ r : R, algebraMap R R⸨X⸩ r = HahnSeries.C r := algebra_map_eq_constant3
  have hc : Φ (mapSeriesRingHom ι (algebraMap L L⸨X⸩ (F.coeff m))) = HahnSeries.C (ι (F.coeff m)) := by
    rw [algebra_map_eq_constant3]
    change Φ ((HahnSeries.C (F.coeff m)).map ι) = _
    rw [HahnSeries.map_C, ← halg]
    exact Φ.commutes _
  have hu : μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) * (μ ^ a) ^ m 0 * (μ ^ b) ^ m 1 =
      μ ^ (a * b) := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast μ (a * m 0), ← zpow_natCast μ (b * m 1), ← zpow_natCast μ (a * b),
      ← zpow_add, ← zpow_add]
    congr 1; push_cast; ring
  have key : ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) *
      ((μ ^ a : Rˣ) : R) ^ m 0 * ((μ ^ b : Rˣ) : R) ^ m 1 = ((μ ^ (a * b) : Rˣ) : R) * ι (F.coeff m) := by
    have h' := congrArg Units.val hu
    push_cast at h' ⊢
    rw [← h']; ring
  have hConstCongr := congrArg (HahnSeries.C : R →+* R⸨X⸩) key
  simp only [map_mul, map_pow] at hConstCongr
  rw [hc]
  simp only [halg]
  linear_combination (Φ (mapSeriesRingHom ι y) ^ m 0 * Φ (mapSeriesRingHom ι z) ^ m 1) * hConstCongr

end WeightedIdeals

theorem relation_coeffs_small (base2 : ScaledAutoGroupoidProperties) (relation : TwoElementRelation) (O : ValuationSubring L) (a b : ℕ)
    (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hy : IsMonicPole a y)
    (hz : IsMonicPole b z) (hyCoeffMem : ∀ n, y.coeff n ∈ O) (hzCoeffMem : ∀ n, z.coeff n ∈ O)
    (hyTailLt : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (y.coeff ((w : ℤ) - a)) < 1)
    (hzTailLt : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (z.coeff ((w : ℤ) - b)) < 1)
    (hF : IsMonicPairRelation a b y z F) :
    (∀ m, F.coeff m ∈ O) ∧
      ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1 := by
  have ht : (single (1 : ℤ) (1 : L) : L⸨X⸩) ≠ 0 := by simp
  set μ : (L⸨X⸩)ˣ := Units.mk0 _ ht with hMuDef
  have hμ : ∀ n : ℤ, ((μ ^ n : (L⸨X⸩)ˣ) : L⸨X⸩) = single n 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, hMuDef, Units.val_mk0, single_one_zpow]
  obtain ⟨Φ, -, hΦ⟩ := ((base2 L⸨X⸩).2 μ).1
  set ι : L →+* L⸨X⸩ := HahnSeries.C with iota3
  have hcoeff : ∀ (c : ℕ) (x : L⸨X⸩) (n : ℤ),
      (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (mapSeriesRingHom ι x)).coeff n = single ((c : ℤ) + n) (x.coeff n) :=
    fun c x n => by
      rw [scaled_map_coeff ι μ Φ hΦ, hμ, iota3, HahnSeries.C_apply, HahnSeries.single_mul_single]; simp
  have hMonicPoleMap : ∀ (c : ℕ) (x : L⸨X⸩), IsMonicPole c x →
      IsMonicPole c (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (mapSeriesRingHom ι x)) := fun c x hx => by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hx.1]; simp
    · rw [hcoeff, hx.2 n hn]; simp
  have hCoeffIntegral : ∀ (c : ℕ) (x : L⸨X⸩), (∀ n, x.coeff n ∈ O) →
      (∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (x.coeff ((w : ℤ) - c)) < 1) →
      LowCoeffsIn (smallCoefficientSubring O : Set L⸨X⸩) c (a * b)
        (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (mapSeriesRingHom ι x)) := fun c x hxCoeff hxm w hw => by
    rw [hcoeff, add_sub_cancel]
    exact single_mem_small_subring O ((O.valuation_le_one_iff _).mpr (hxCoeff _))
      (fun hw0 => hxm w (by omega) hw)
  have hSingleNe : Finsupp.single (1 : Fin 2) a ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at this
    omega
  have hCoeffFormula : ∀ m, (weightScaledPolynomial ι μ a b F).coeff m =
      single (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (F.coeff m) := fun m => by
    rw [weightScaledPolynomial_coeff, hμ, iota3, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hrel : IsMonicPairRelation a b (HahnSeries.C ((μ ^ a : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (mapSeriesRingHom ι y))
      (HahnSeries.C ((μ ^ b : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (mapSeriesRingHom ι z)) (weightScaledPolynomial ι μ a b F) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [aeval_weightedHomogeneous, hF.1]; simp
    · by_contra hw
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = 0 := by
        by_contra h
        exact hw (hF.2 m (MvPolynomial.mem_support_iff.mpr h))
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X_pow] at hG ⊢
      rw [hCoeffFormula]
      by_cases h1 : Finsupp.single 1 a = m
      · subst h1
        simp only [hSingleNe.symm, ↓reduceIte] at hG ⊢
        have hLeadCoeffOne : F.coeff (Finsupp.single 1 a) = 1 := by linear_combination hG
        rw [hLeadCoeffOne]
        simp [mul_comm]
      · by_cases h0 : Finsupp.single 0 b = m
        · subst h0
          simp only [hSingleNe, ↓reduceIte] at hG ⊢
          have hF0 : F.coeff (Finsupp.single 0 b) = -1 := by linear_combination hG
          rw [hF0]
          simp [mul_comm]
        · simp only [h1, h0, ↓reduceIte, sub_zero, add_zero] at hG ⊢
          rw [hG]; simp
  have hS := (relation L⸨X⸩ a b _ _ ha hb hab (hMonicPoleMap a y hy) (hMonicPoleMap b z hz)).2.1 _ (smallCoefficientSubring O) hrel
    (hCoeffIntegral a y hyCoeffMem hyTailLt) (hCoeffIntegral b z hzCoeffMem hzTailLt)
  have hmem : ∀ m, O.valuation (F.coeff m) ≤ 1 := fun m => by
    have h := (hS m).1 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ))
    rwa [hCoeffFormula, HahnSeries.coeff_single_same] at h
  refine ⟨fun m => (O.valuation_le_one_iff _).mp (hmem m), fun m h1 h0 => ?_⟩
  by_cases hCoeffZero46 : F.coeff m = 0
  · rw [hCoeffZero46, map_zero]; exact zero_lt_one
  have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m ≠ 0 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow,
      Ne.symm h1, Ne.symm h0, ↓reduceIte, sub_zero, add_zero]
    exact hCoeffZero46
  have hw := hF.2 m (MvPolynomial.mem_support_iff.mpr hG)
  have h := (hS m).2 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (by omega)
  rwa [hCoeffFormula, HahnSeries.coeff_single_same] at h

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.SmallCoefficientRelations
