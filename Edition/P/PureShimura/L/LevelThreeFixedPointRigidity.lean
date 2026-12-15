/- Reading edition
Shows an operator congruent to the identity modulo 3 fixes anything it fixes periodically,
transfers this to polynomial substitutions over ℤ, ℚ and ℂ, and deduces frame invariants
are fixed by the level-three congruence subgroup.
-/

import Mathlib
import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows

set_option autoImplicit false
noncomputable section

namespace PureShimura2.matrixSubring2
open Matrix

section Auxiliary17
variable {M : Type} [AddCommGroup M]

theorem eq_zero_of_infinitely_three_divisible (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem pow_congruent_mod_three (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def powerSum2 (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem powerSum_telescope (m : ℕ) (x : M) : powerSum2 T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [powerSum2]
  | succ m ih =>
    rw [powerSum2, Finset.sum_range_succ, LinearMap.add_apply, ← powerSum2, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem powerSum_injective_of_not_dvd_three (eq_one_of_pow_eq_one_of_reduction : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, powerSum2 T m x = 0 → x = 0 := by
  apply eq_zero_of_infinitely_three_divisible sep
  intro x hx
  choose y hy using pow_congruent_mod_three T hT
  have e : powerSum2 T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [powerSum2, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have hCoprime : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one hCoprime.symm] at this
    exact_mod_cast this
  have hBezout := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at hBezout
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← hBezout]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply eq_one_of_pow_eq_one_of_reduction
  rw [← map_zsmul, ← hx', hx]

theorem powerSum_three_injective (eq_one_of_pow_eq_one_of_reduction : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, powerSum2 T 3 x = 0 → x = 0 := by
  apply eq_zero_of_infinitely_three_divisible sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : powerSum2 T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [powerSum2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := eq_one_of_pow_eq_one_of_reduction _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply eq_one_of_pow_eq_one_of_reduction
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem fixed_of_periodic_unipotent (eq_one_of_pow_eq_one_of_reduction : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := powerSum_injective_of_not_dvd_three T hT eq_one_of_pow_eq_one_of_reduction sep m hm (T x - x) (by rw [powerSum_telescope, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have hIter := ih (T ^ 3) (pow_congruent_mod_three T hT 3) h3
    have := powerSum_three_injective T hT eq_one_of_pow_eq_one_of_reduction sep (T x - x) (by rw [powerSum_telescope, hIter, sub_self])
    exact sub_eq_zero.mp this

end Auxiliary17

section Valuations
open MvPolynomial
variable {n : ℕ}

def intSubstitution (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem intSubstitution_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (intSubstitution R g p) = intSubstitution S g (map f p) := by
  have : (map f).comp (intSubstitution R g).toRingHom = (intSubstitution S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [intSubstitution]
    · intro i; simp [intSubstitution, map_sum]
  exact RingHom.congr_fun this p

theorem intSubstitution_iterate_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((intSubstitution R g)^[k] p) = (intSubstitution S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, intSubstitution_map]

theorem intSubstitution_const {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    intSubstitution R g (C a) = C a := by simp [intSubstitution]

theorem intSubstitution_fixed_of_periodic_int (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (intSubstitution ℤ γ)^[j] p = p) : intSubstitution ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, intSubstitution ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [intSubstitution, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, intSubstitution ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, intSubstitution ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [intSubstitution_const]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have eq_one_of_pow_eq_one_of_reduction : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra hNonzero
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hNonzero) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := fixed_of_periodic_unipotent eq_one_of_pow_eq_one_of_reduction sep j hj (intSubstitution ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem exists_clear_denominators13 (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨firstScale, h1, firstPoly, e1⟩ := hp
    obtain ⟨N2, h2, secondPoly, e2⟩ := hq
    refine ⟨firstScale * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * firstPoly + C (firstScale : ℤ) * secondPoly, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem intSubstitution_fixed_of_periodic_rat (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (intSubstitution ℚ γ)^[j] p = p) : intSubstitution ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := exists_clear_denominators13 p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (intSubstitution ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (intSubstitution ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, intSubstitution_const, ih]
  have hq' : (intSubstitution ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [intSubstitution_iterate_map, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (intSubstitution_fixed_of_periodic_int γ h3 j hj q hq')
  rw [intSubstitution_map, hq, map_mul, intSubstitution_const] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def applyCoeffwise (dualFunctional : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange dualFunctional (map_zero dualFunctional) P.coeff)

theorem applyCoeffwise_coeff (dualFunctional : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (applyCoeffwise dualFunctional P).coeff m = dualFunctional (P.coeff m) := rfl

theorem applyCoeffwise_add (dualFunctional : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    applyCoeffwise dualFunctional (P + Q) = applyCoeffwise dualFunctional P + applyCoeffwise dualFunctional Q := by
  ext m; rw [applyCoeffwise_coeff, MvPolynomial.coeff_add, MvPolynomial.coeff_add, applyCoeffwise_coeff, applyCoeffwise_coeff, map_add]

theorem applyCoeffwise_substitution (dualFunctional : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    applyCoeffwise dualFunctional (intSubstitution ℂ γ P) = intSubstitution ℚ γ (applyCoeffwise dualFunctional P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), intSubstitution R γ (monomial u b) =
        C b * map (Int.castRingHom R) (intSubstitution ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [intSubstitution_map, map_monomial, map_one, ← intSubstitution_const γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : applyCoeffwise dualFunctional (monomial u a) = monomial u (dualFunctional a) := by
      ext m; rw [applyCoeffwise_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [applyCoeffwise_coeff, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, applyCoeffwise_add, applyCoeffwise_add, hp, hq, map_add]

theorem intSubstitution_fixed_of_periodic_complex (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (intSubstitution ℂ γ)^[j] P = P) : intSubstitution ℂ γ P = P := by
  have hi : ∀ (dualFunctional : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      applyCoeffwise dualFunctional ((intSubstitution ℂ γ)^[k] P) = (intSubstitution ℚ γ)^[k] (applyCoeffwise dualFunctional P) := by
    intro dualFunctional k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, applyCoeffwise_substitution]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro dualFunctional
  have h1 := intSubstitution_fixed_of_periodic_rat γ h3 j hj (applyCoeffwise dualFunctional P) (by rw [← hi, hP])
  rw [← applyCoeffwise_substitution] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [applyCoeffwise_coeff] at h2
  rw [map_sub, h2, sub_self]

end Valuations

section Adjoint
open MvPolynomial
variable {n : ℕ}

def complexSubstitution {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem substitute_eq_complexSubstitution {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    hbStep (Int.castRingHom ℂ) g Q = complexSubstitution g (map (Int.castRingHom ℂ) Q) := by
  unfold hbStep
  rw [complexSubstitution, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem complexSubstitution_mul {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : complexSubstitution (g * h) p = complexSubstitution h (complexSubstitution g p) := by
  have : complexSubstitution (g * h) = (complexSubstitution h).comp (complexSubstitution g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [complexSubstitution, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem complexSubstitution_one {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : complexSubstitution (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : complexSubstitution (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [complexSubstitution, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem complexSubstitution_iterate {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (complexSubstitution A)^[j] p = complexSubstitution (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, complexSubstitution_one]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, complexSubstitution_mul]

theorem complexSubstitution_injective_of_unit {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : complexSubstitution M p = complexSubstitution M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (complexSubstitution M⁻¹) h
  rwa [← complexSubstitution_mul, ← complexSubstitution_mul, e, complexSubstitution_one, complexSubstitution_one] at this

theorem exists_right_inverse_of_full_rank2 {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem ad_int_cast_complex {m : ℕ} (L : LieLattice2 m) (v : Vec2 m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [PureShimura2.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def adLinearMap4 {m : ℕ} (L : LieLattice2 m) : Vec2 m ℂ →ₗ[ℂ] SquareMatrix m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [PureShimura2.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [PureShimura2.ad, Finset.smul_sum, smul_smul]

theorem intertwining_cast_complex {m : ℕ} (L : LieLattice2 m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : Vec2 m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (adLinearMap4 L) =
      (LinearMap.mulRight ℂ A).comp ((adLinearMap4 L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : Vec2 m ℂ) = fun k => ((Pi.single i (1 : ℤ) : Vec2 m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : Vec2 m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, ad_int_cast_complex, ad_int_cast_complex]
    have hMapMul : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← hMapMul, ← hMapMul, h]
  exact LinearMap.congr_fun key x

end Adjoint

section LieAlgebra2
open MvPolynomial
open normProduct (GradedPairingData Frame)

theorem domainActionMatrix_mul (D : Datum2) (g h : IntGL D.n) : EntrywiseAnalyticAt.domainActionMatrix D (g * h) = EntrywiseAnalyticAt.domainActionMatrix D g * EntrywiseAnalyticAt.domainActionMatrix D h := by
  ext i j; simp [EntrywiseAnalyticAt.domainActionMatrix, Matrix.mul_apply]

theorem domainActionMatrix_one (D : Datum2) : EntrywiseAnalyticAt.domainActionMatrix D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [EntrywiseAnalyticAt.domainActionMatrix, Matrix.one_apply, h]

theorem permutationTags_arithmeticAction (D : Datum2) (γ : IntGL D.n) (y : Vec2 D.n ℝ) : permutationTags (act2 γ y) = EntrywiseAnalyticAt.domainActionMatrix D γ *ᵥ permutationTags y := by
  funext i; simp [permutationTags, act2, EntrywiseAnalyticAt.domainActionMatrix, Matrix.mulVec, dotProduct]

theorem frame_invariant_fixed_by_congruence {D : Datum2} {s : GradedPairingData} {l : ℕ} {H : Transfer4.WeightedLieData s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : DefinesGroup H 𝒬) (hFrameE2 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : IntGL D.n) (hA : IsAut2 D.L D.y₀ γ) (h3 : sameValueAt 3 γ.1 1) :
    complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D γ) (complexSubstitution E₀ (map (Int.castRingHom ℂ) Q)) = complexSubstitution E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, hInvariant, hAux, -⟩ := hFrameE2
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := exists_right_inverse_of_full_rank2 hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := EntrywiseAnalyticAt.domainActionMatrix D γ with hADef
  set A' := EntrywiseAnalyticAt.domainActionMatrix D γ⁻¹
  have hMulInv : A * A' = 1 := by rw [← domainActionMatrix_mul, mul_inv_cancel, domainActionMatrix_one]
  have hAdConj : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := intertwining_cast_complex D.L γ.1 hA.1
  have hLeftInv4 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have hKerStable : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [hAux] at hx ⊢
    intro y' hy'
    have hm : y' ∈ act2 γ '' hermitianDomain2 D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', hyMem, rfl⟩ := hm
    have e : ad D.L ℂ (permutationTags (act2 γ y'')) * A = A * ad D.L ℂ (permutationTags y'') := by
      rw [permutationTags_arithmeticAction]; exact (hAdConj _).symm
    show ad D.L ℂ (permutationTags (act2 γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' hyMem
    show A *ᵥ (ad D.L ℂ (permutationTags y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (permutationTags y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, hLeftInv4, sub_self]
    have h1 := hKerStable _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have hPowComm : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hConjAd : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := hLeftInv4 y
    have hMulVecEq : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← hInvariant, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, hAdConj]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, hInvariant, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [hMulVecEq, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have hGUnit : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', hMulInv, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have hPowLie : ∀ i : ℕ, Lie.isAutomorphismMatrix H.L (G ^ i) := by
    intro i
    refine ⟨hGUnit.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, hConjAd, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hInvertible : FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have hFixed29 : ∀ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), complexSubstitution k q = q := by
    intro k hk
    have := (((hc ℂ hInvertible k).1).mp hk).2 Q hQ
    rwa [substitute_eq_complexSubstitution] at this
  choose δ hDeltaMem7 k hkLeG hkEq5 using fun i : ℕ => hS (G ^ i) (hPowLie i)
  have hPeriod : ∀ a b : ℕ, a < b → complexSubstitution (G ^ a) q = complexSubstitution (G ^ b) q → ∃ j, 0 < j ∧ complexSubstitution (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, complexSubstitution_mul] at e
    exact (complexSubstitution_injective_of_unit _ (hGUnit.pow a) e).symm
  obtain ⟨a, b, hNonzero, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, hDeltaMem7 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have hOrbitEq : complexSubstitution (G ^ a) q = complexSubstitution (G ^ b) q := by
    rw [hkEq5 a, hkEq5 b, complexSubstitution_mul, complexSubstitution_mul, hFixed29 _ (hkLeG a), hFixed29 _ (hkLeG b), hδ]
  obtain ⟨j, hj, hFixed⟩ : ∃ j, 0 < j ∧ complexSubstitution (G ^ j) q = q := by
    rcases lt_or_gt_of_ne hNonzero with h | h
    · exact hPeriod a b h hOrbitEq
    · exact hPeriod b a h hOrbitEq.symm
  have hDvdThree : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : intSubstitution ℂ γ.1 = complexSubstitution A := rfl
  have hIterFix : (intSubstitution ℂ γ.1)^[j] (complexSubstitution E₀ q) = complexSubstitution E₀ q := by
    rw [hsub, complexSubstitution_iterate, ← complexSubstitution_mul, ← hPowComm, complexSubstitution_mul, hFixed]
  have := intSubstitution_fixed_of_periodic_complex γ.1 hDvdThree j hj _ hIterFix
  rwa [hsub] at this

theorem bounded_theta_setup_exists3 : BoundedThetaSetupExists := by
  intro D s l H ν 𝒬 E₀ hE hBf γ hγ Q hQ
  rw [substitute_eq_complexSubstitution, substitute_eq_complexSubstitution, complexSubstitution_mul]
  set P := complexSubstitution E₀ (map (Int.castRingHom ℂ) Q)
  let stabilizer : Subgroup (IntGL D.n) :=
    { carrier := {g | complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g) P = P := hg
        have hh' : complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D h) P = P := hh
        show complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D (g * h)) P = P
        rw [domainActionMatrix_mul, complexSubstitution_mul, hg', hh']
      one_mem' := by
        show complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D 1) P = P
        rw [domainActionMatrix_one, complexSubstitution_one]
      inv_mem' := fun {g} hg => by
        have hg' : complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g) P = P := hg
        show complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g⁻¹) P = P
        calc complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g⁻¹) P = complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g⁻¹) (complexSubstitution (EntrywiseAnalyticAt.domainActionMatrix D g) P) := by rw [hg']
          _ = P := by rw [← complexSubstitution_mul, ← domainActionMatrix_mul, mul_inv_cancel, domainActionMatrix_one, complexSubstitution_one]                                         }
  have hle : D.level2 3 ≤ stabilizer := by
    show Subgroup.closure _ ≤ stabilizer
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact frame_invariant_fixed_by_congruence hE.standard_statement.1 hE.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end LieAlgebra2

end PureShimura2.matrixSubring2
