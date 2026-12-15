/- Reading edition
Develops coefficientwise differentiation and an infinitesimal derivation, proves
compatibility with coefficient maps, and constructs an explicit solution of the associated
differential equation for products.
-/

import Mathlib

noncomputable section

namespace ArithBounds

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def coeffDerivative (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def mixedWronskian (G u : R[X][X]) : R[X][X] :=
  derivative G * coeffDerivative u - coeffDerivative G * derivative u

def iteratedWronskian (G u : R[X][X]) : R[X][X] :=
  derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G)

end CommRing

def SatisfiesDifferentialEquation {K : Type} [Field K] (G u w : K[X][X]) : Prop := iteratedWronskian G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem coeff_coeff_derivative (u : R[X][X]) (i : ℕ) :
    (coeffDerivative u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [coeffDerivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem coeff_derivative_zero {K : Type} [Field K] : coeffDerivative (0 : K[X][X]) = 0 := by
  simp [coeffDerivative]

theorem coeff_derivative_add2 {R : Type} [CommRing R] (P Q : R[X][X]) :
    coeffDerivative (P + Q) = coeffDerivative P + coeffDerivative Q := by
  ext1 i
  simp [coeff_coeff_derivative]

section Field

variable {K : Type} [Field K]

theorem coeff_derivative_mul (a b : K[X][X]) :
    coeffDerivative (a * b) = coeffDerivative a * b + a * coeffDerivative b := by
  ext1 n
  simp [coeff_coeff_derivative, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem coeff_derivative_C2 (q : K[X]) : coeffDerivative (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [coeff_coeff_derivative, coeff_C, *]

theorem coeff_derivative_C_C (c : K) : coeffDerivative (C (C c) : K[X][X]) = 0 := by
  rw [coeff_derivative_C2, derivative_C, map_zero]

end Field

theorem coeff_derivative_const_mul {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    coeffDerivative (C (C c) * P) = C (C c) * coeffDerivative P := by
  ext1 i
  simp [coeff_coeff_derivative, coeff_C_mul]

theorem nat_degree_coeff_derivative_le {K : Type} [Field K] (Q : K[X][X]) :
    (coeffDerivative Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_coeff_derivative, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem map_coeff_derivative {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (coeffDerivative u).map (mapRingHom φ) = coeffDerivative (u.map (mapRingHom φ)) := by
  ext1 i
  simp [coeff_coeff_derivative, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem coeff_derivative_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    coeffDerivative (∑ i ∈ s, f i) = ∑ i ∈ s, coeffDerivative (f i) := by
  ext1 n
  simp [coeff_coeff_derivative, finsetSum_coeff]

theorem infinitesimal_derivation_add (a b : K[X][X]) :
    mixedWronskian G (a + b) = mixedWronskian G a + mixedWronskian G b := by
  simp only [mixedWronskian, coeff_derivative_add2, derivative_add]
  ring

theorem infinitesimal_derivation_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    mixedWronskian G (∑ i ∈ s, f i) = ∑ i ∈ s, mixedWronskian G (f i) := by
  simp only [mixedWronskian, coeff_derivative_sum, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem infinitesimal_derivation_mul (a b : K[X][X]) :
    mixedWronskian G (a * b) = mixedWronskian G a * b + a * mixedWronskian G b := by
  simp only [mixedWronskian, coeff_derivative_mul, derivative_mul]
  ring

theorem infinitesimal_derivation_C (q : K[X]) :
    mixedWronskian G (C q) = derivative G * C (derivative q) := by
  simp [mixedWronskian, coeff_derivative_C2]

theorem infinitesimal_derivation_one : mixedWronskian G 1 = 0 := by
  simpa using infinitesimal_derivation_C G 1

theorem infinitesimal_derivation_self : mixedWronskian G G = 0 := by
  rw [mixedWronskian, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem infinitesimal_derivation_const_mul (G u : K[X][X]) (c : K) :
    mixedWronskian G (C (C c) * u) = C (C c) * mixedWronskian G u := by
  simp only [mixedWronskian, coeff_derivative_const_mul, derivative_C_mul]
  ring

theorem map_infinitesimal_derivation {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (mixedWronskian G u).map (mapRingHom f) =
      mixedWronskian (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [mixedWronskian, derivative_map, map_coeff_derivative]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem iteratedWronskian_add (G P Q : R[X][X]) :
    iteratedWronskian G (P + Q) = iteratedWronskian G P + iteratedWronskian G Q := by
  simp only [iteratedWronskian, mixedWronskian, coeff_derivative_add2, derivative_add]
  ring

theorem iteratedWronskian_const_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    iteratedWronskian G (C (C c) * P) = C (C c) * iteratedWronskian G P := by
  simp only [iteratedWronskian, mixedWronskian, coeff_derivative_const_mul, derivative_C_mul]
  ring

theorem iteratedWronskian_sum_const_mul (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    iteratedWronskian G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * iteratedWronskian G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedWronskian, mixedWronskian, coeffDerivative]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, iteratedWronskian_add, iteratedWronskian_const_mul, ih]

theorem iteratedWronskian_derivative_self (G : R[X][X]) : iteratedWronskian G (derivative G) = 0 := by
  rw [iteratedWronskian, mul_comm, sub_self]

theorem iteratedWronskian_map {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (iteratedWronskian G u).map (mapRingHom φ) =
      iteratedWronskian (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [iteratedWronskian, mixedWronskian, derivative_map, map_coeff_derivative]

end CommRing

section Field

variable {K : Type} [Field K]

theorem differential_equation_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : SatisfiesDifferentialEquation G u w) :
    SatisfiesDifferentialEquation (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold SatisfiesDifferentialEquation at *
  rw [← iteratedWronskian_map, h, Polynomial.map_mul]

theorem differential_equation_of_product (G₁ G₂ : K[X][X]) :
    SatisfiesDifferentialEquation (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * coeffDerivative G₁ - coeffDerivative G₂ * derivative G₁))) +
        derivative G₂ * mixedWronskian (G₁ * G₂) (derivative G₁) -
          derivative G₁ * mixedWronskian (G₁ * G₂) (derivative G₂)) := by
  simp only [SatisfiesDifferentialEquation, iteratedWronskian, mixedWronskian, derivative_mul, derivative_add,
    coeff_derivative_mul, coeff_derivative_add2]
  ring

theorem derivative_ne_zero_of_monic {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end ArithBounds
