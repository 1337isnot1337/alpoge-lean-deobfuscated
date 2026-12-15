/- Reading edition
P.M56700 · Why does the maximal domain contain x or x⁻¹?

Let Ω be algebraically closed and g : B → Ω maximal in the sense of P.M06401. Fix x ≠ 0.
If neither x nor x⁻¹ belongs to B, P.M82452 gives polynomials p and q with coefficients in ker g,
p(x) = 1 and q(x⁻¹) = 1 (source lines 86–93). Lines 69–84 rule this out by induction on a
bound for deg p + deg q.

The step (lines 21–60). Let n = deg p ≥ k = deg q with n > 0. Multiplying q(x⁻¹) = 1 by xᵏ
shows that s = Xᵏq(1/X) − Xᵏ vanishes at x (lines 27–29). The coefficient of Xᵏ in s is
u = q₀ − 1, where q₀ is the constant term of q. Since g(q₀) = 0, g(u) = −1, and P.M82452
makes u invertible in B. Let c = pₙu⁻¹, with pₙ the leading coefficient of p, and replace p
by p − cXⁿ⁻ᵏs. The value at x is still 1 and the term of degree n is gone. The coefficients
stay in the kernel because g(c) = g(pₙ)g(u⁻¹) = 0.

If deg q is larger, the same step with x and x⁻¹ exchanged lowers deg q (lines 80–84).

The end (lines 62–67). When the larger degree is 0, that polynomial is the constant 1. Its
coefficient should be in the kernel, but g(1) = 1.

P.M71848 uses the result to make B a valuation ring.
-/

import P.Arithmetic.P.PartialRingMapExtensionDichotomy

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

def CoeffsInKernel (g : B →+* Ω) (p : B[X]) : Prop := ∀ i, g (p.coeff i) = 0

theorem eval_reflect_of_eval_inv {x : K} (x0 : x ≠ 0) (q : B[X]) (h : eval₂ B.subtype x⁻¹ q = 1) :
    eval₂ B.subtype x (reflect q.natDegree q) = x ^ q.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
  have e := eval₂_reflect_mul_pow B.subtype x⁻¹ q.natDegree q le_rfl
  rw [h, invOf_eq_inv, inv_inv] at e
  calc eval₂ B.subtype x (reflect q.natDegree q)
      = eval₂ B.subtype x (reflect q.natDegree q) * x⁻¹ ^ q.natDegree * x ^ q.natDegree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ x0, one_pow, mul_one]
    _ = x ^ q.natDegree := by rw [e, one_mul]

theorem reduce (hE : IsMaximalPartialHom B g) {x : K} (x0 : x ≠ 0) {p q : B[X]} (hp : CoeffsInKernel g p) (hq : CoeffsInKernel g q)
    (hpx : eval₂ B.subtype x p = 1) (hqx : eval₂ B.subtype x⁻¹ q = 1) (hd : q.natDegree ≤ p.natDegree)
    (hn : 0 < p.natDegree) :
    ∃ p' : B[X], CoeffsInKernel g p' ∧ eval₂ B.subtype x p' = 1 ∧ p'.natDegree < p.natDegree := by
  set n := p.natDegree
  set k := q.natDegree
  set s : B[X] := reflect k q - X ^ k
  have hEvalZero : eval₂ B.subtype x s = 0 := by
    rw [eval₂_sub, eval_reflect_of_eval_inv x0 q hqx, eval₂_X_pow, sub_self]
  set u : B := q.coeff 0 - 1
  have hGUNeZero : g u ≠ 0 := by simp [u, hq 0]
  set v : B := ⟨_, inv_mem_of_map_ne_zero hE hGUNeZero⟩
  have hUVOne : u * v = 1 := Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_map_ne_zero hGUNeZero))
  have sk : s.coeff k = u := by
    rw [coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  have hsNatDegree : s.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have rj : revAt k j = j := by rw [← revAtFun_eq]; exact ite_eq_right (by omega)
    rw [coeff_sub, coeff_reflect, rj,
      coeff_eq_zero_of_natDegree_lt hj, coeff_X_pow, ite_eq_right (by omega), sub_zero]
  set r : B[X] := X ^ (n - k) * s
  have hCoeffEq : r.coeff n = u := by
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, sk]
  have hrNatDegree : r.natDegree ≤ n :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := B) (n - k); omega)
  set c : B := p.coeff n * v
  refine ⟨p - C c * r, fun i => ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, map_sub, map_mul, map_mul, hp i, hp n]
    ring
  · rw [eval₂_sub, eval₂_mul, eval₂_mul, hEvalZero, mul_zero, mul_zero, sub_zero, hpx]
  · have hNatDegLe : (p - C c * r).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans hrNatDegree))
    have cn : (p - C c * r).coeff n = 0 := by
      rw [coeff_sub, coeff_C_mul, hCoeffEq, mul_assoc, mul_comm v u, hUVOne, mul_one, sub_self]
    refine lt_of_le_of_ne hNatDegLe fun e => ?_
    have hLeadZero : (p - C c * r).leadingCoeff = 0 := by rw [leadingCoeff, e, cn]
    rw [leadingCoeff_eq_zero] at hLeadZero
    rw [hLeadZero, natDegree_zero] at e
    omega

theorem false_of_eval_one_of_nat_degree_zero {x : K} {p : B[X]} (hp : CoeffsInKernel g p) (hpx : eval₂ B.subtype x p = 1) (h0 : p.natDegree = 0) : False := by
  rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hpx
  have e : p.coeff 0 = 1 := Subtype.ext hpx
  have z := hp 0
  rw [e, map_one] at z
  exact one_ne_zero z

theorem false_of_eval_one_of_nat_degree_add_le (hE : IsMaximalPartialHom B g) (N : ℕ) : ∀ x : K, x ≠ 0 → ∀ p q : B[X], CoeffsInKernel g p → CoeffsInKernel g q →
    eval₂ B.subtype x p = 1 → eval₂ B.subtype x⁻¹ q = 1 → p.natDegree + q.natDegree ≤ N → False := by
  induction N with
  | zero => intro x _ p q hp _ hpx _ hN; exact false_of_eval_one_of_nat_degree_zero hp hpx (by omega)
  | succ N ih =>
    intro x x0 p q hp hq hpx hqx hN
    rcases le_total q.natDegree p.natDegree with h | h
    · rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · exact false_of_eval_one_of_nat_degree_zero hp hpx h0
      · obtain ⟨p', h1, h2, h3⟩ := reduce hE x0 hp hq hpx hqx h h0
        exact ih x x0 p' q h1 hq h2 hqx (by omega)
    · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exact false_of_eval_one_of_nat_degree_zero hq hqx h0
      · have hEvalOne : eval₂ B.subtype x⁻¹⁻¹ p = 1 := by rwa [inv_inv]
        obtain ⟨q', h1, h2, h3⟩ := reduce hE (inv_ne_zero x0) hq hp hqx hEvalOne h h0
        exact ih x x0 p q' hp h1 hpx h2 (by omega)

theorem val [IsAlgClosed Ω] (hE : IsMaximalPartialHom B g) {x : K} (x0 : x ≠ 0) : x ∈ B ∨ x⁻¹ ∈ B := by
  by_contra c
  rw [not_or] at c
  rcases exists_common_root_or_kernel_eval_one hE x with ⟨ω, hω⟩ | ⟨p, hp, hpx⟩
  · exact c.1 (hE x ω hω)
  rcases exists_common_root_or_kernel_eval_one hE x⁻¹ with ⟨ω, hω⟩ | ⟨q, hq, hqx⟩
  · exact c.2 (hE _ ω hω)
  exact false_of_eval_one_of_nat_degree_add_le hE _ x x0 p q hp hq hpx hqx le_rfl

end ArithmeticCore.Pipeline.ValuationExtension
