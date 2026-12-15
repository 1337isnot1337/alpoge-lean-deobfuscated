/- Reading edition
Proves basic valuation identities for grid geometry data including multiplicativity,
agreement with the P-adic valuation on integers, injectivity of origin scaling, and the
P-adic scaling property.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.L.LatticeGrowthRateViaShifts

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem eq_of_scale_origin_pow_eq (T : Closed2) {m n : ℕ}
    (h : T.scale2 (m : ℝ) (T.o.pow Unit) = T.scale2 (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := RelShift.rel_unit_shift_unit (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, RelShift.rel_unit_shift_unit (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem intCast_ne_zero_of_charZero (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem natCast_ne_zero_of_charZero (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := intCast_ne_zero_of_charZero (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem mem_and_val_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have hPowMem18 : B.T.o.pow Unit ∈ B.T.C Unit := Closed2.base_pow_mem_closed
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ hPowMem18
  have h2 := B.scalar (κ := Unit) b hb _ hPowMem18
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.tensorPow_mem (B.val b : ℝ) _ hPowMem18)
  have hMulSmulOne : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.scale2 (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [hMulSmulOne, ← SubmoduleModel.Sub.map_map2, h2', h3, RelShift.shift_shift_unit] at h1
  have h4 := eq_of_scale_origin_pow_eq B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem val_one2 : B.val 1 = 0 := by
  have hPowMem18 : B.T.o.pow Unit ∈ B.T.C Unit := Closed2.base_pow_mem_closed
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ hPowMem18
  rw [one_smul, SubmoduleModel.Sub.map_one2, OrderIso.apply_symm_apply] at h
  apply eq_of_scale_origin_pow_eq B.T
  rw [← h, Nat.cast_zero, Closed2.shift_zero hPowMem18]

theorem val_neg2 {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.mem_and_val_mul hn1 hn1
    rw [neg_one_mul, neg_neg, B.val_one2] at h
    omega
  rw [neg_eq_neg_one_mul, B.mem_and_val_mul hn1 ha, h1, zero_add]

theorem val_prime_pow (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := natCast_ne_zero_of_charZero 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.val_one2
  | succ e ih => rw [pow_succ, B.mem_and_val_mul (pow_ne_zero _ hP) hP, ih, B.proj4]

theorem val_natCast_eq_zero_of_not_dvd {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := natCast_ne_zero_of_charZero 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := natCast_ne_zero_of_charZero 𝔽 P.prop.ne_zero
  have hCastPMemPrime : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.basePlace _ hP 1).2 (by rw [B.proj4])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.basePlace _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ hCastPMemPrime)
  have h2 := (B.basePlace 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.val_one2] at h2
  omega

theorem val_nat_cast7 {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := natCast_ne_zero_of_charZero 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.mem_and_val_mul (pow_ne_zero _ hP) (natCast_ne_zero_of_charZero 𝔽 hm),
    B.val_prime_pow, B.val_natCast_eq_zero_of_not_dvd hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem val_int_cast6 {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.val_nat_cast7 hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.val_neg2 (natCast_ne_zero_of_charZero 𝔽 hn), B.val_nat_cast7 hn]
    simp [padicValInt]

theorem place_tree_compatible : B.T.isPadicScaling P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (intCast_ne_zero_of_charZero 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toCoordPolynomial (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [toCoordPolynomial, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.val_int_cast6 hq] at h
  exact h

end ZeroEstimates.Field.IntegralModelData

namespace ZeroEstimates.Field.ReductionData6
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

end ZeroEstimates.Field.ReductionData6
