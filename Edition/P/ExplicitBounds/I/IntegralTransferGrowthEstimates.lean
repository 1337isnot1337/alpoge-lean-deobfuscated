/- Reading edition
Combines explicit bounds for integral coordinate transfer, auxiliary heights and enlarged
growth to establish a uniform estimate at the next growth level.
-/

import P.ExplicitBounds.P.ProjectiveEstimateLevelAssembly
import P.PrimeSelection.E.ExplicitPowerOfTwoBounds
import P.ExplicitBounds.P.PrimeSelectionBoundEnlargement

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore

section BasicProperties
variable {X x z a b : ℕ}

private theorem mul_le_pow_add2 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem pow_le_pow_mul (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem le_pow_of_exponent_le (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem add_le_pow_succ (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := le_pow_of_exponent_le hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem add_one_le_pow_succ (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  add_le_pow_succ hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem le_pow_of_le_two_pow (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end BasicProperties

private theorem transfer_bound_le_pow (k : ℕ) : IntegralCoordinateTransfer.transferBound k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : IntegralCoordinateTransfer.relationHeightFactor k k ≤ (k + 2) ^ 14 := by
    unfold IntegralCoordinateTransfer.relationHeightFactor
    exact le_pow_of_exponent_le hX (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow_of_le_two_pow hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul h₂ 2))
      (pow_le_pow_mul h₂ 5))
      (by norm_num)
  have hN : IntegralCoordinateTransfer.normHeightFactor k ≤ (k + 2) ^ 9 := by
    unfold IntegralCoordinateTransfer.normHeightFactor
    exact le_pow_of_exponent_le hX (mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₂ 5)) (by norm_num)
  have hT : IntegralCoordinateTransfer.coordinateHeightFactor k ≤ (k + 2) ^ 7 := by
    unfold IntegralCoordinateTransfer.coordinateHeightFactor
    exact le_pow_of_exponent_le hX (mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₁ 3)) (by norm_num)
  have hS : IntegralCoordinateTransfer.relationHeightFactor k k + IntegralCoordinateTransfer.normHeightFactor k +
      IntegralCoordinateTransfer.coordinateHeightFactor k ≤ (k + 2) ^ 16 :=
    add_le_pow_succ hX (add_le_pow_succ hX hR hN (by norm_num)) hT (by norm_num)
  unfold IntegralCoordinateTransfer.transferBound
  exact le_pow_of_exponent_le hX (mul_le_pow_add2 (mul_le_pow_add2
    (le_pow_of_le_two_pow hX (show 32 ≤ 2 ^ 5 by norm_num)) (pow_le_pow_mul h₁ 2)) hS) (by norm_num)

private theorem log_radius_sq_le {b v : ℕ} (hWitness : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    PrimeBounds.logRadius b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := PrimeBounds.logRadius_sq_le h₂
  omega

private theorem auxiliary_height_le_pow {X v c n E : ℕ} (hWitness : 2 ≤ v) (hvLeX : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    PrimeBounds.auxiliaryHeight c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := hWitness.trans hvLeX
  have hCnLe : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := log_radius_sq_le hWitness hCnLe
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * PrimeBounds.logRadius (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have hVLeX : v ≤ X ^ 1 := by simpa using hvLeX
  have hNLeX : n ≤ X ^ 1 := by simpa using hn.trans hvLeX
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * PrimeBounds.logRadius (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 4 ≤ 2 ^ 2 by norm_num))
      (le_pow_of_le_two_pow hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : PrimeBounds.logRadius (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 85 ≤ 2 ^ 7 by norm_num)) hVLeX)
  have hVPowLe : v ^ 5 ≤ X ^ (1 * 5) := pow_le_pow_mul hVLeX 5
  have hCnLeX : c * n ≤ X ^ (5 + 1 * 5) :=
    hCnLe.trans (mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 30 ≤ 2 ^ 5 by norm_num)) hVPowLe)
  have h₂ : 128 * n ^ 3 * PrimeBounds.logRadius (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    le_pow_of_exponent_le hX (mul_le_pow_add2 (mul_le_pow_add2 (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow_of_le_two_pow hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul hNLeX 3)) hd')
      (pow_le_pow_mul hCnLeX 4)) (pow_le_pow_mul hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ hCnLe).trans_eq (by ring)
  have h₃ := le_pow_of_exponent_le hX (pow_le_pow_mul h₂ (c * n)) e₂
  have hPowLe24 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hOneLePow10 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold PrimeBounds.auxiliaryHeight
  exact le_pow_of_exponent_le hX (mul_le_pow_add2 h₁ h₃) (by omega)

private theorem explicit_growth_le_pow {X v n m : ℕ} (hWitness : 2 ≤ v) (hvLeX : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    PrimeBounds.explicitGrowth n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := hWitness.trans hvLeX
  have hPow2Le8 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hOneLePow10 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    le_pow_of_exponent_le hX (mul_le_pow_add2 (pow_le_pow_mul (mul_le_pow_add2
      (le_pow_of_le_two_pow hX (show 100 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul hm 3)) 200)
      (pow_le_pow_mul (le_pow_of_le_two_pow hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.PrimeLifting.growthParameter n * 530 ≤ 1166000 * v := by
    unfold E.PrimeLifting.growthParameter orderCutoff
    omega
  have e : 700000000 * v ^ 8 * (E.PrimeLifting.growthParameter n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold PrimeBounds.explicitGrowth
  exact le_pow_of_exponent_le hX (pow_le_pow_mul h₁ _) e

private theorem enlarged_growth_mul_transfer_le_pow {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth (y ^ 2 + 1) s n (IntegralCoordinateTransfer.transferBound
        k) + 1) * IntegralCoordinateTransfer.transferBound k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with hDef8
  set v := y + 2 with hvDef
  have hX : 2 ≤ X := by omega
  have hWitness : 2 ≤ v := by omega
  have hvLeX : v ≤ X := by omega
  have hK := transfer_bound_le_pow k
  rw [← hDef8] at hK
  have hVLePow6 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have hPow6Le9 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowLe24 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hOneLePow10 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hPow8Le9 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hOneLePow9 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * IntegralCoordinateTransfer.transferBound k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    mul_le_pow_add2 (le_pow_of_le_two_pow hX (show 1000 ≤ 2 ^ 10 by norm_num)) (pow_le_pow_mul hK 8)
  have hY : 2 * (1000 * IntegralCoordinateTransfer.transferBound k ^ 8) + 2 ≤ X ^ 196 :=
    le_pow_of_exponent_le hX (add_le_pow_succ hX (mul_le_pow_add2 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * IntegralCoordinateTransfer.transferBound k ^ 8 with hkOneDef
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with hA1Def
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : AbcCriteria.amplificationFactor a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold AbcCriteria.amplificationFactor
    exact le_pow_of_exponent_le hX (pow_le_pow_mul hY _) eT
  have hE : PrimeBounds.inputScale s k₁ ≤ X ^ (3136 * v) := by
    unfold PrimeBounds.inputScale
    exact le_pow_of_exponent_le hX (pow_le_pow_mul hY _) (by omega)
  have hD := auxiliary_height_le_pow (n := n) hWitness hvLeX hc (by omega) hE
  have hm : (AbcCriteria.amplificationFactor a₁ s n k₁ + 1) *
      PrimeBounds.auxiliaryHeight ((2 * s + 3) * a₁) n (PrimeBounds.inputScale s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    le_pow_of_exponent_le hX (mul_le_pow_add2 (add_one_le_pow_succ hX hT) (pow_le_pow_mul hD 2)) (by omega)
  have hL := explicit_growth_le_pow (n := n) hWitness hvLeX (by omega) hm
  have hloc : PrimeBounds.amplifiedGrowth (PrimeBounds.scaledGrowth PrimeBounds.explicitGrowth) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold PrimeBounds.amplifiedGrowth PrimeBounds.scaledGrowth
    exact le_pow_of_exponent_le hX (mul_le_pow_add2 (add_one_le_pow_succ hX hL) hT) (by omega)
  have hB : PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth (y ^ 2 + 1) s n
      (IntegralCoordinateTransfer.transferBound k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * IntegralCoordinateTransfer.transferBound k ^ 8 *
      (PrimeBounds.amplifiedGrowth (PrimeBounds.scaledGrowth PrimeBounds.explicitGrowth) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact le_pow_of_exponent_le hX (pow_le_pow_mul (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow_of_le_two_pow hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (pow_le_pow_mul hK 8))
      (add_one_le_pow_succ hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left hWitness 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact le_pow_of_exponent_le hX (mul_le_pow_add2 (add_one_le_pow_succ hX hB) hK) (by omega)

private theorem self_le_growth4 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ baseGrowth a b := by
    unfold baseGrowth
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem self_le_iterate_of_self_le3 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (self_le_iterate_of_self_le3 h m b).trans (h _)

private theorem pow_le_forwardStep2 {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ baseGrowth a y := by
    unfold baseGrowth
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact self_le_iterate_of_self_le3 (self_le_growth4 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem sq_add_one_le_transfer_bound {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    IntegralCoordinateTransfer.transferBound k := by
  have hS : 1 ≤ IntegralCoordinateTransfer.relationHeightFactor k k + IntegralCoordinateTransfer.normHeightFactor k +
      IntegralCoordinateTransfer.coordinateHeightFactor k := by
    have : 0 < IntegralCoordinateTransfer.coordinateHeightFactor k :=
        by unfold IntegralCoordinateTransfer.coordinateHeightFactor; positivity
    omega
  have h : (k + 1) ^ 2 ≤ IntegralCoordinateTransfer.transferBound k := by
    unfold IntegralCoordinateTransfer.transferBound
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (IntegralCoordinateTransfer.relationHeightFactor     k k +
          IntegralCoordinateTransfer.normHeightFactor k + IntegralCoordinateTransfer.coordinateHeightFactor     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem integral_transfer_forward_bound : PrimeSelectionReduction := by
  unfold PrimeSelectionReduction holdsAfterForwardStep uniformPrimeSelectionBound
  intro hSpec pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have hKLeCode : k ≤ IntegralCoordinateTransfer.transferBound k := (Nat.le_self_pow
      (by norm_num) k).trans (IntegralCoordinateTransfer.sq_le_transfer_bound k)
  have hA := sq_add_one_le_transfer_bound hyk
  have hSmallCard : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := hSpec (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (IntegralCoordinateTransfer.transferBound k) (hSmallCard hι) (hSmallCard hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans hKLeCode))
    (hs.trans (hyk.trans hKLeCode))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (enlarged_growth_mul_transfer_le_pow hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (pow_le_forwardStep2 step y))
  have pos : 0 < IntegralCoordinateTransfer.transferBound k := by
    unfold IntegralCoordinateTransfer.transferBound IntegralCoordinateTransfer.normHeightFactor
    positivity
  exact SubspaceTheorem2.prime_selection_bound_mono hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end ArithBounds.ProjectiveEstimates.OrderedLevels
