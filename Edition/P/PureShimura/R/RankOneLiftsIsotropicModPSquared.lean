/- Reading edition
Shows that if two integer matrices reduce mod an odd prime p to rank-one matrices with a
common column vector and are isotropic mod p², then their mixed Gram product also vanishes
mod p².
-/

import Mathlib
import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs

set_option autoImplicit false

namespace PureShimura2.ModPFrobenius
open scoped Matrix

theorem transpose_mul_mul_apply_eq_dotProduct {n : ℕ} (κ A A' : SquareMatrix n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem dotProduct_mulVec_symm7 {n : ℕ} (κ : SquareMatrix n ℤ) (hκ : κᵀ = κ) (v w : Vec2 n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem bilinear_expand_shifted {n : ℕ} (κ : SquareMatrix n ℤ) (hκ : κᵀ = κ) (X c c' : Vec2 n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := dotProduct_mulVec_symm7 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem column_decomp_mod_p {n p : ℕ} [NeZero p] (A : SquareMatrix n ℤ) (x u : Vec2 n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : Vec2 n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem dvd_of_sq_dvd_mul_add {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem two_ne_zero_zmod4 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem sq_dvd_cross_term {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 linCoeffU coeffC coeffW linCoeff2 quotB v0 hFirstFamily quotBSq coeffV TriBits quotBMix C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (hVNeZero2 : ((v0 : ℤ) : ZMod p) ≠ 0)
    (hDvdU : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * linCoeffU + u0 * linCoeffU) + p ^ 2 * coeffC)
    (hj0 : (p : ℤ) ^ 2 ∣ coeffW * u0 * q + p * (coeffW * linCoeffU + u0 * linCoeff2) + p ^ 2 * quotB)
    (hM00 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * hFirstFamily + v0 * hFirstFamily) + p ^ 2 * quotBSq)
    (hDvdV : (p : ℤ) ^ 2 ∣ coeffV * v0 * q + p * (coeffV * hFirstFamily + v0 * TriBits) + p ^ 2 * quotBMix) :
    (p : ℤ) ^ 2 ∣ coeffW * coeffV * q + p * (coeffW * TriBits + coeffV * linCoeff2) + p ^ 2 * C := by
  have h2 := two_ne_zero_zmod4 hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hCastZero : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans hDvdU
      have h4 : (p : ℤ) ∣ p * (u0 * linCoeffU + u0 * linCoeffU) + p ^ 2 * coeffC :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * linCoeffU + u0 * linCoeffU) + p ^ 2 * coeffC -
        (p * (u0 * linCoeffU + u0 * linCoeffU) + p ^ 2 * coeffC) = u0 * u0 * q by ring] at h5
    have hCentral := hCastZero _ h1
    push_cast at hCentral
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp hCentral).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have hCentralU := hCastZero _ (dvd_of_sq_dvd_mul_add hP (a := u0 * u0 * q' + (u0 * linCoeffU + u0 * linCoeffU)) (b := coeffC)
    (by convert hDvdU using 1; ring))
  have fj := hCastZero _ (dvd_of_sq_dvd_mul_add hP (a := coeffW * u0 * q' + (coeffW * linCoeffU + u0 * linCoeff2)) (b := quotB)
    (by convert hj0 using 1; ring))
  have hCentralV := hCastZero _ (dvd_of_sq_dvd_mul_add hP (a := v0 * v0 * q' + (v0 * hFirstFamily + v0 * hFirstFamily)) (b := quotBSq)
    (by convert hM00 using 1; ring))
  have hCentralUV := hCastZero _ (dvd_of_sq_dvd_mul_add hP (a := coeffV * v0 * q' + (coeffV * hFirstFamily + v0 * TriBits)) (b := quotBMix)
    (by convert hDvdV using 1; ring))
  push_cast at hCentralU fj hCentralV hCentralUV
  have a0 : 2 * (linCoeffU : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * linCoeffU + u0 * q') = 0 := by linear_combination hCentralU
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have hLinU : 2 * (linCoeff2 : ZMod p) + coeffW * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * linCoeff2 + coeffW * q') = 0 := by
      linear_combination 2 * fj - (coeffW : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have hLinV : 2 * (hFirstFamily : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * hFirstFamily + v0 * q') = 0 := by linear_combination hCentralV
    exact (mul_eq_zero.mp h7).resolve_left hVNeZero2
  have hLinUV : 2 * (TriBits : ZMod p) + coeffV * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * TriBits + coeffV * q') = 0 := by
      linear_combination 2 * hCentralUV - (coeffV : ZMod p) * hLinV
    exact (mul_eq_zero.mp h7).resolve_left hVNeZero2
  have hG : (p : ℤ) ∣ coeffW * coeffV * q' + (coeffW * TriBits + coeffV * linCoeff2) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (coeffW * coeffV * q' + (coeffW * TriBits + coeffV * linCoeff2)) = 0 := by
      linear_combination (coeffW : ZMod p) * hLinUV + (coeffV : ZMod p) * hLinU
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem cross_isotropic_mod_sq : isotropic_rank_one_pair_orthogonal_mod_sq := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, hBProp⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', hBPrimeProp⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using column_decomp_mod_p B x u hBProp
  choose c' hc' using column_decomp_mod_p B' x u' hBPrimeProp
  have hOrthMod : ∀ A A' : SquareMatrix n ℤ, sameValueAt (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, transpose_mul_mul_apply_eq_dotProduct] at h1
    exact_mod_cast h1
  obtain ⟨jIdx, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨lIdx, hulNe⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have hValCast : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u jIdx).val : ℤ)) : ZMod p) ≠ 0 := by rw [hValCast]; exact hj0
  have hVNeZero2 : ((((u' lIdx).val : ℤ)) : ZMod p) ≠ 0 := by rw [hValCast]; exact hulNe
  intro j l
  have hDvdU := hOrthMod B B hB jIdx jIdx
  rw [hc jIdx, bilinear_expand_shifted κ hκ] at hDvdU
  have hRelEq := hOrthMod B B hB j jIdx
  rw [hc j, hc jIdx, bilinear_expand_shifted κ hκ] at hRelEq
  have hM00 := hOrthMod B' B' hB' lIdx lIdx
  rw [hc' lIdx, bilinear_expand_shifted κ hκ] at hM00
  have hDvdV := hOrthMod B' B' hB' l lIdx
  rw [hc' l, hc' lIdx, bilinear_expand_shifted κ hκ] at hDvdV
  rw [sub_zero, transpose_mul_mul_apply_eq_dotProduct, hc j, hc' l, bilinear_expand_shifted κ hκ]
  push_cast
  exact sq_dvd_cross_term hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 hVNeZero2 hDvdU hRelEq hM00 hDvdV

end PureShimura2.ModPFrobenius
