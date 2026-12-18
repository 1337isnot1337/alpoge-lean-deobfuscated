/- Reading edition
Uses Hasse derivatives and a common rescaling factor to give the already monic state
equations simple roots. The unscaled left and right data stay fixed. The scale and the
root point are multiplied by `commonScale S`. Under `2 ≤ X` and `r ≤ b`, rescaled
coefficients are small with parameter `(b + 2) ^ 3`. Warning: `boundedStructure_zero`
proves smallness of the zero polynomial, not a property of a bounded structure. Warning:
`vanishingOrder` gives the zero polynomial order zero, not infinite order.
-/

import P.ExplicitBounds.L.LevelBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
namespace simpleRootRescaling
open Polynomial

section CommutativeRing
variable {A : Type*} [CommRing A]

theorem coeff_comp_c_mul_x (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def rescale2 (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem coeff_rescale2 (p : A[X]) (m c c' k : ℕ) : (rescale2 p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [rescale2, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem nat_degree_rescale_le (p : A[X]) (m c c' : ℕ) : (rescale2 p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_rescale2, ite_eq_right (by omega)]

theorem monic_rescale (p : A[X]) (m c c' : ℕ) : (rescale2 p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (nat_degree_rescale_le p m c c') (by simp [coeff_rescale2])

theorem rescale_comp_c_mul_x (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (rescale2 p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeff_comp_c_mul_x, coeff_rescale2, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end CommutativeRing

section Order
variable {K : Type*} [Field K]

def vanishingOrder (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem one_le_vanishing_order {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    vanishingOrder g z := by
  by_contra h
  have h0 : vanishingOrder g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← vanishingOrder, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem vanishing_order_le_nat_degree (g : K[X]) (z : K) : vanishingOrder g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasse_deriv_pred_order_eval_zero (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (vanishingOrder g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := one_le_vanishing_order hg hz; unfold vanishingOrder at this ⊢; omega)

theorem deriv_hasse_pred_order_eval_ne_zero [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (vanishingOrder g z - 1) g)).eval z ≠ 0 := by
  have h1 := one_le_vanishing_order hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (vanishingOrder g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (vanishingOrder g z - 1) = vanishingOrder g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section CoefficientSmallnessBounds
variable {σ : Type}

theorem coeff_l1_norm_c_mul_le (n : ℤ) (P : MvPolynomial σ ℤ) : ArithBounds.coeffL1Norm (MvPolynomial.C n * P) ≤
    n.natAbs * ArithBounds.coeffL1Norm P := by
  unfold ArithBounds.coeffL1Norm
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem small_c_mul {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : Construction6.Small2 X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : Construction6.Small2 X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (coeff_l1_norm_c_mul_le n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem small_one {X B : ℕ} (hX : 1 ≤ X) : Construction6.Small2 X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [Construction6.coeffL1Norm] using Nat.one_le_pow _ _ hX⟩

theorem boundedStructure_zero {X B : ℕ} : Construction6.Small2 X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [Construction6.coeffL1Norm]⟩

end CoefficientSmallnessBounds

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a)

def specializedEquation2 (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.leftCoordinates).toRingHom

def order (i : Fin r) : ℕ := vanishingOrder (specializedEquation2 S i) (scaledLeftCoordinate S i)

def simpleRootEquation (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def simpleRootDegree (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def leadingBinomial (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def otherBinomialProduct (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, leadingBinomial S j

def commonScale : ℕ := ∏ j, leadingBinomial S j

def rescaledEquation (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  rescale2 (simpleRootEquation S i) (simpleRootDegree S i) (leadingBinomial S i) (otherBinomialProduct S i)

variable (i : Fin r)

theorem specialized_equation_ne_zero : specializedEquation2 S i ≠ 0 :=
  ((S.hEntries2 i).1.map _).ne_zero

theorem specialized_equation_eval_zero : (specializedEquation2 S i).eval (scaledLeftCoordinate S i) = 0 := by
  rw [specializedEquation2, eval_map]; exact (S.hEntries2 i).2.2

theorem one_le_order : 1 ≤ order S i := one_le_vanishing_order (specialized_equation_ne_zero S i)
    (specialized_equation_eval_zero S i)

theorem order_le_equation_degree : order S i ≤ (S.eqn i).natDegree :=
  (vanishing_order_le_nat_degree _ _).trans ((S.hEntries2 i).1.natDegree_map _).le

theorem one_le_simple_root_degree : 1 ≤ simpleRootDegree S i := by
  have := one_le_order S i; have := order_le_equation_degree S i; unfold simpleRootDegree; omega

theorem coeff_simple_root_equation (k : ℕ) : (simpleRootEquation S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem simple_root_top_coeff :
    (simpleRootEquation S i).coeff (simpleRootDegree S i) = (leadingBinomial S i : MvPolynomial (Fin s) ℤ) := by
  have := one_le_order S i; have := order_le_equation_degree S i
  rw [coeff_simple_root_equation, simpleRootDegree, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.hEntries2 i).1.coeff_natDegree, mul_one, leadingBinomial]

theorem simple_root_equation_degree_le : (simpleRootEquation S i).natDegree ≤ simpleRootDegree S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := one_le_order S i
    rw [coeff_simple_root_equation, coeff_eq_zero_of_natDegree_lt (by unfold simpleRootDegree at hk; omega),
        mul_zero]

theorem simple_root_equation_eval_zero :
    (simpleRootEquation S i).eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i) = 0 := by
  rw [← eval_map, simpleRootEquation, ← hasseDeriv_map]
  exact hasse_deriv_pred_order_eval_zero _ _ (specialized_equation_ne_zero S i) (specialized_equation_eval_zero S i)

theorem simple_root_deriv_eval_ne_zero :
    (derivative (simpleRootEquation S i)).eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom
        (scaledLeftCoordinate S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, simpleRootEquation, ← hasseDeriv_map]
  exact deriv_hasse_pred_order_eval_ne_zero _ _ (specialized_equation_ne_zero S i) (specialized_equation_eval_zero S i)

theorem leading_binomial_pos : 0 < leadingBinomial S i := Nat.choose_pos (by have := order_le_equation_degree S i; omega)

theorem common_scale_eq_mul_other_product : commonScale S = leadingBinomial S i * otherBinomialProduct S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem other_binomial_product_pos : 0 < otherBinomialProduct S i := Finset.prod_pos fun j _ => leading_binomial_pos S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a) (i : Fin r)

theorem common_scale_pos : 0 < commonScale S := Finset.prod_pos fun j _ => leading_binomial_pos S j

theorem rescaled_equation_has_simple_root :
    (rescaledEquation S i).eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom
        ((commonScale S : ℚ) * scaledLeftCoordinate S i) = 0 ∧
    (derivative (rescaledEquation S i)).eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom
      ((commonScale S : ℚ) * scaledLeftCoordinate S i) ≠ 0 := by
  have hc := rescale_comp_c_mul_x (simpleRootEquation S i) (c' := otherBinomialProduct S i) (one_le_simple_root_degree S i)
    (simple_root_top_coeff S i) (simple_root_equation_degree_le S i)
  have hK : ((leadingBinomial S i * otherBinomialProduct S i : ℕ) : ℚ) = commonScale S := by
    rw [common_scale_eq_mul_other_product S i]
  have hN : ((leadingBinomial S i ^ (simpleRootDegree S i - 1) * otherBinomialProduct S i ^ simpleRootDegree S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (leading_binomial_pos S i).ne')
        (pow_ne_zero _ (other_binomial_product_pos S i).ne'))
  unfold rescaledEquation
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, simple_root_equation_eval_zero, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (simple_root_deriv_eval_ne_zero S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a) (i : Fin r)

theorem rescaling_product_le_cubic_power {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem leading_binomial_le_pow (hX : 2 ≤ X) : leadingBinomial S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.hEntries2 i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem binomial_product_le_pow (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, leadingBinomial S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => leading_binomial_le_pow S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem rescaled_equation_coeff_small (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    Construction6.Small2 X ((b + 2) ^ 3) ((rescaledEquation S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have hEqnNatDegreeLeB := (S.hEntries2 i).2.1.1
  have ho := one_le_order S i
  have ho' := order_le_equation_degree S i
  rw [rescaledEquation, coeff_rescale2]
  split_ifs with h1 h2
  · exact small_one hX1
  · have hk : k < simpleRootDegree S i := lt_of_le_of_ne h1 h2
    unfold simpleRootDegree at hk h1
    set e := leadingBinomial S i ^ (simpleRootDegree S i - 1 - k) * otherBinomialProduct S i ^ (simpleRootDegree S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (simpleRootEquation S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeff_simple_root_equation]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine small_c_mul _ _ ((S.hEntries2 i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (rescaling_product_le_cubic_power hX1)
    have hOneLeXPow2 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have hLeB : simpleRootDegree S i ≤ b := (Nat.sub_le _ _).trans hEqnNatDegreeLeB
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (leading_binomial_le_pow S i hX) _).trans (Nat.pow_le_pow_right hOneLeXPow2 (by omega))
    · exact (Nat.pow_le_pow_left (binomial_product_le_pow S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hOneLeXPow2) (by omega))
  · exact boundedStructure_zero

end Bounds

end simpleRootRescaling

open simpleRootRescaling in
theorem exists_simple_root_state : simpleRootRescaling := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have hOneLeXPow2 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have hRowEq : ∀ i, (((S.scale * (commonScale S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (commonScale S : ℚ) * scaledLeftCoordinate S i := fun i => by
    simp only [scaledLeftCoordinate]; push_cast; ring
  let S' : Construction6.SumProductState X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * commonScale S
      hDenom3 := ⟨mul_ne_zero S.hDenom3.1 (Nat.cast_ne_zero.2 (common_scale_pos S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.hDenom3.2 (binomial_product_le_pow S hX hr _)).trans
            (le_trans ?_ (rescaling_product_le_cubic_power hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hOneLeXPow2))))
              hOneLeXPow2⟩
      eqn := rescaledEquation S
      hEntries2 := fun i => ⟨monic_rescale _ _ _ _,
        ⟨(nat_degree_rescale_le _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.hEntries2 i).2.1.1.trans hB)),
          rescaled_equation_coeff_small S i hX hr⟩, by rw [hRowEq]; exact (rescaled_equation_has_simple_root S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (rescaled_equation_has_simple_root S i).2
  rwa [← hRowEq] at this

end ArithBounds.ProjectiveEstimates.LevelBounds
