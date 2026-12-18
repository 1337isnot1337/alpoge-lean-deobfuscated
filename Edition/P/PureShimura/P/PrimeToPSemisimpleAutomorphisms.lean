/- Reading edition
Develops adjoint matrices from structure constants, the Killing form, p-integral elements
and Lagrange idempotents, then builds polynomial automorphisms with denominators prime to
p whose fixed vectors are exactly the adjoint kernel.
-/

import Mathlib
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.SemisimpleCongruenceAutomorphism

section
open Matrix

variable {n : ℕ} (L : LieLattice2 n)

abbrev structureMatrix (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem ad_eq_sum_smul_structMatrix (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • structureMatrix L R i := rfl

theorem ad_apply2 (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_add (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_sum (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ad_add, ih]

theorem structMatrix_commutator (R : Type) [CommRing R] (i j : Fin n) :
    structureMatrix L R i * structureMatrix L R j - structureMatrix L R j * structureMatrix L R i = ∑ k, (L.c i k j : R) • structureMatrix L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [structureMatrix, Int.cast_smul_eq_zsmul] using h

theorem ad_mulVec_eq_double_sum (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_structConst_eq_commutator (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = structureMatrix L R i * structureMatrix L R j - structureMatrix L R j * structureMatrix L R i := by
  rw [structMatrix_commutator]; rfl

theorem ad_bracket_eq_commutator2 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [ad_mulVec_eq_double_sum, ad_sum]
  simp only [ad_sum, ad_smul, ad_structConst_eq_commutator]
  rw [ad_eq_sum_smul_structMatrix, ad_eq_sum_smul_structMatrix, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • structureMatrix L R i) * (x j • structureMatrix L R j) = ∑ i, ∑ j, (z j • structureMatrix L R j) * (x i • structureMatrix L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem ad_mulVec_anticomm (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply2, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem killingMatrix_apply_eq_trace (R : Type) [CommRing R] (a b : Fin n) : killingMatrix2 L R a b = (structureMatrix L R a * structureMatrix L R b).trace := by
  simp only [killingMatrix2, Matrix.of_apply, structureMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem ad_transpose_mul_killing (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * killingMatrix2 L R = -(killingMatrix2 L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, killingMatrix_apply_eq_trace, ad_apply2]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (structureMatrix L R k * structureMatrix L R b).trace =
      ∑ i, x i * ((structureMatrix L R i * structureMatrix L R a - structureMatrix L R a * structureMatrix L R i) * structureMatrix L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [structMatrix_commutator, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (structureMatrix L R a * structureMatrix L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (structureMatrix L R a * (structureMatrix L R i * structureMatrix L R b - structureMatrix L R b * structureMatrix L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [structMatrix_commutator, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (structureMatrix L R a * (structureMatrix L R b * structureMatrix L R i)).trace = (structureMatrix L R i * (structureMatrix L R a * structureMatrix L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((structureMatrix L R i * structureMatrix L R a - structureMatrix L R a * structureMatrix L R i) * structureMatrix L R b).trace +
      (structureMatrix L R a * (structureMatrix L R i * structureMatrix L R b - structureMatrix L R b * structureMatrix L R i)).trace = 0 := by
    have e3 : (structureMatrix L R i * structureMatrix L R a * structureMatrix L R b).trace = (structureMatrix L R i * (structureMatrix L R a * structureMatrix L R b)).trace := by
      rw [Matrix.mul_assoc]
    have hTraceAssoc : (structureMatrix L R a * structureMatrix L R i * structureMatrix L R b).trace = (structureMatrix L R a * (structureMatrix L R i * structureMatrix L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, e3, hTraceAssoc, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem pow_transpose_mul_of_skew (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem aeval_transpose_mul_of_skew (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, pow_transpose_mul_of_skew G A h, mul_smul_comm]

theorem mulVec_dot_eq_conj_quadratic (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem aeval_mulVec_eq_zero_of_sq_zero (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (hWitness : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := aeval_transpose_mul_of_skew G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := aeval_transpose_mul_of_skew G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [mulVec_dot_eq_conj_quadratic, mulVec_dot_eq_conj_quadratic, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra hNonzero
    have := hG.dotProduct_mulVec_pos hNonzero
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, hWitness]; simp
  apply pos
  rw [mulVec_dot_eq_conj_quadratic, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem squarefree_minpoly_of_sq_kernel (A : Matrix (Fin n) (Fin n) ℚ)
    (hSemisimple : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have hMinpoly3 : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have hWitness : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (hSemisimple r _ hWitness) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd hMinpoly3
  have hrhNe : r * h ≠ 0 := by
    intro e; apply hMinpoly3; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd hrhNe
  have hr0 : r ≠ 0 := by rintro rfl; simp at hMinpoly3
  have hhNe : h ≠ 0 := by rintro rfl; simp at hMinpoly3
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 hhNe), Polynomial.natDegree_mul hr0 hhNe] at this
  have hrDegZero : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at hrDegZero
  obtain ⟨c, rfl⟩ := hrDegZero
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section HasLocalFactorNetwork
variable {K : Type} [Field K] (p : ℕ)

def HasLocalFactorNetwork : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem mem_pIntegral_of_integral (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ HasLocalFactorNetwork (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem pIntegral_add (hp : p.Prime) {z w : K} (hz : z ∈ HasLocalFactorNetwork (K := K) p) (hw : w ∈ HasLocalFactorNetwork (K := K) p) :
    z + w ∈ HasLocalFactorNetwork (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, hcMem8⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) hcMem8)

theorem pIntegral_mul (hp : p.Prime) {z w : K} (hz : z ∈ HasLocalFactorNetwork (K := K) p) (hw : w ∈ HasLocalFactorNetwork (K := K) p) :
    z * w ∈ HasLocalFactorNetwork (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, hcMem8⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz hcMem8

theorem pIntegral_neg {z : K} (hz : z ∈ HasLocalFactorNetwork (K := K) p) : -z ∈ HasLocalFactorNetwork (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem pIntegral_sub (hp : p.Prime) {z w : K} (hz : z ∈ HasLocalFactorNetwork (K := K) p) (hw : w ∈ HasLocalFactorNetwork (K := K) p) :
    z - w ∈ HasLocalFactorNetwork (K := K) p := by
  rw [sub_eq_add_neg]; exact pIntegral_add hp hz (pIntegral_neg hw)

theorem pIntegral_sum (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ HasLocalFactorNetwork (K := K) p) :
    ∑ i ∈ s, f i ∈ HasLocalFactorNetwork (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_pIntegral_of_integral hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact pIntegral_add hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem not_dvd_den_of_rat_pIntegral [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ HasLocalFactorNetwork (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have hbNe : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hbNe
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end HasLocalFactorNetwork

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem algEquiv_mem_integralClosure (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem one_add_p_mul_inv_pIntegral (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ HasLocalFactorNetwork (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have hsIntegral : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have huIntegral : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem hsIntegral ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have hProdForm : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (algEquiv_mem_integralClosure τ ha) hy)
        (mul_mem (mul_mem hsIntegral (algEquiv_mem_integralClosure τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := hProdForm Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with hqDef2
  have hPNe : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hQuotIntegral : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hQuotIntegral
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have hqNe : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [hqDef2, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact hqNe ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have hqNormProd : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [hqDef2, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => algEquiv_mem_integralClosure σ huIntegral
  have hqEq : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← hqEq, hqNormProd, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← hqEq, hqNormProd, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem pow_torsionOrder_eq_one3 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have hWitness : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) hWitness
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section FieldAux
variable {K : Type} [Field K]

theorem finite_solutions_prod_pow_eq_one {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (baseElt : G) (hk : k baseElt ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set prodPoly : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set rootValue : K := -(a baseElt)⁻¹
  have hr0 : 1 + rootValue * a baseElt = 0 := by simp [rootValue, ha0 baseElt]
  have hOtherNe : ∀ σ, σ ≠ baseElt → 1 + rootValue * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a baseElt := by
      have h0 := ha0 baseElt
      simp only [rootValue, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have hNonzero : prodPoly - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval rootValue) h
    simp only [eval_sub, eval_zero, sub_eq_zero, prodPoly, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hOneLeZ2 : ∏ σ, (1 + rootValue * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ baseElt) (by rw [hr0]; exact zero_pow (by omega))
      have hProdNe11 : ∏ σ, (1 + rootValue * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = baseElt
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (hOtherNe σ hσ)
      exact hProdNe11 (e.trans hOneLeZ2)
    · have hOneLeZ2 : ∏ σ, (1 + rootValue * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ baseElt) (by rw [hr0]; exact zero_pow (by omega))
      have hProdNe11 : ∏ σ, (1 + rootValue * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = baseElt
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (hOtherNe σ hσ)
      exact hProdNe11 (e.symm.trans hOneLeZ2)
  refine ⟨(prodPoly - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hNonzero, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [prodPoly, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end FieldAux
end

section
open Polynomial

section FieldSection5
variable {K : Type} [Field K] [DecidableEq K]

def leftKer (rootSet2 : Finset K) (ν : K) : K := ∏ μ ∈ rootSet2.erase ν, (ν - μ)
def Place2 (rootSet2 : Finset K) (ν : K) : K[X] := ∏ μ ∈ rootSet2.erase ν, (X - C μ)
def lagrangeInterpolant (rootSet2 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ rootSet2, C ((c ν - 1) * (leftKer rootSet2 ν)⁻¹) * Place2 rootSet2 ν

variable {rootSet2 : Finset K}

theorem nodeProduct_ne_zero {ν : K} : leftKer rootSet2 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem eval_lagrangeBasis (ν ν' : K) : (Place2 rootSet2 ν).eval ν' = ∏ μ ∈ rootSet2.erase ν, (ν' - μ) := by
  simp [Place2, eval_prod]

theorem eval_lagrangeBasis_self (ν : K) : (Place2 rootSet2 ν).eval ν = leftKer rootSet2 ν := by rw [eval_lagrangeBasis]; rfl

theorem eval_lagrangeBasis_of_ne {ν ν' : K} (hν' : ν' ∈ rootSet2) (h : ν' ≠ ν) : (Place2 rootSet2 ν).eval ν' = 0 := by
  rw [eval_lagrangeBasis]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem eval_lagrangeInterpolant (c : K → K) {ν' : K} (hν' : ν' ∈ rootSet2) : (lagrangeInterpolant rootSet2 c).eval ν' = c ν' := by
  simp only [lagrangeInterpolant, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [eval_lagrangeBasis_self]; have := nodeProduct_ne_zero (rootSet2 := rootSet2) (ν := ν'); field_simp; ring
  · intro ν _ hNonzero; rw [eval_lagrangeBasis_of_ne hν' (Ne.symm hNonzero), mul_zero]
  · intro h; exact absurd hν' h

theorem map_lagrangeBasis_of_stable (σ : K ≃+* K) (hInvariant22 : ∀ ν, ν ∈ rootSet2 ↔ σ ν ∈ rootSet2) (ν : K) :
    (Place2 rootSet2 ν).map (σ : K →+* K) = Place2 rootSet2 (σ ν) := by
  simp only [Place2, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (hInvariant22 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [hInvariant22]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem map_nodeProduct_of_stable (σ : K ≃+* K) (hInvariant22 : ∀ ν, ν ∈ rootSet2 ↔ σ ν ∈ rootSet2) (ν : K) : σ (leftKer rootSet2 ν) = leftKer rootSet2 (σ ν) := by
  simp only [leftKer, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (hInvariant22 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [hInvariant22]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem map_lagrangeInterpolant_of_equivariant (σ : K ≃+* K) (hInvariant22 : ∀ ν, ν ∈ rootSet2 ↔ σ ν ∈ rootSet2) (c : K → K)
    (hc : ∀ ν ∈ rootSet2, σ (c ν) = c (σ ν)) : (lagrangeInterpolant rootSet2 c).map (σ : K →+* K) = lagrangeInterpolant rootSet2 c := by
  simp only [lagrangeInterpolant, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (hInvariant22 ν).mp hν
  · intro ν hν; rw [hInvariant22]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [map_lagrangeBasis_of_stable σ hInvariant22]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, map_nodeProduct_of_stable σ hInvariant22]

theorem lagrangeBasis_mem_lifts (hInvariant22 : ∀ μ ∈ rootSet2, μ ∈ integralClosure ℤ K) (ν : K) :
    Place2 rootSet2 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, hInvariant22 μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end FieldSection5
end

section
open Polynomial
variable {K : Type} [Field K]

theorem exists_linearFunctional_ne_zero [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have hProdForm : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have hCoordEval : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots hProdForm, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← hCoordEval]; exact h0)

theorem exists_int_mul_of_den_dvd2 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem exists_additive_int_labeling [Algebra ℚ K] [FiniteDimensional ℚ K] (rootSet2 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ rootSet2, ∀ y ∈ rootSet2, x + y ∈ rootSet2 → e (x + y) = e x + e y) ∧
      (∀ x ∈ rootSet2, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_linearFunctional_ne_zero (rootSet2.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ rootSet2, (ℓ x).den with hN
  have hNNe : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set scaledFunctional : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with hScaledDef
  have hcast : ∀ x ∈ rootSet2, ((⌊scaledFunctional x⌋ : ℤ) : ℚ) = scaledFunctional x := fun x hx => by
    obtain ⟨z, hz⟩ := exists_int_mul_of_den_dvd2 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : scaledFunctional x = z := by simp only [hScaledDef, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊scaledFunctional x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : scaledFunctional x = (N : ℚ) * ℓ x := by simp [hScaledDef]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hNNe h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem exists_integral_separating_element [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hAlphaInj : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => hAlphaInj σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => hAlphaInj σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem exists_int_clearing_inv_nodeProduct (rootSet2 : Finset K) (hint : ∀ ν ∈ rootSet2, ν ∈ integralClosure ℤ K) :
    ∃ D_one_pos : ℤ, D_one_pos ≠ 0 ∧ ∀ ν ∈ rootSet2, (D_one_pos : K) * (leftKer rootSet2 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have hIntegralClosure : ∀ ν ∈ rootSet2, leftKer rootSet2 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ rootSet2, leftKer rootSet2 ν with hPEq
  have hPIntegral : P ∈ integralClosure ℤ K := prod_mem hIntegralClosure
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => nodeProduct_ne_zero
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp hPIntegral)
  obtain ⟨D_one_pos, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (D_one_pos : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨D_one_pos, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have hPSplit : P = leftKer rootSet2 ν * ∏ μ ∈ rootSet2.erase ν, leftKer rootSet2 μ := (Finset.mul_prod_erase _ _ hν).symm
    have hNonzero : leftKer rootSet2 ν ≠ 0 := nodeProduct_ne_zero
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (leftKer rootSet2 ν)⁻¹ =
        (∏ μ ∈ rootSet2.erase ν, leftKer rootSet2 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [hPSplit]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => hIntegralClosure μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => algEquiv_mem_integralClosure σ hPIntegral)

end NF

section Good
variable (p : ℕ) (s : K)
def Good (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ HasLocalFactorNetwork (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ HasLocalFactorNetwork (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem growth_one (hp : p.Prime) : Good p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, mem_pIntegral_of_integral hp (zero_mem _), by simp⟩, ⟨0, mem_pIntegral_of_integral hp (zero_mem _), by simp⟩⟩
theorem isGrowthFunction_mul2 (hp : p.Prime) (hs : s ∈ HasLocalFactorNetwork (K := K) p) {z w : K} (hz : Good p s z) (hw : Good p s w) :
    Good p s (z * w) := by
  obtain ⟨hzNe7, ⟨a, ha, haEq⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, hbEq⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero hzNe7 hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact pIntegral_add hp (pIntegral_add hp ha hb) (pIntegral_mul hp (pIntegral_mul hp hs ha) hb)
  · rw [haEq, hbEq]; ring
  · exact pIntegral_add hp (pIntegral_add hp ha' hb') (pIntegral_mul hp (pIntegral_mul hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem growth_inv {z : K} (hz : Good p s z) : Good p s z⁻¹ := by
  obtain ⟨hzNe7, h1, h2⟩ := hz
  exact ⟨inv_ne_zero hzNe7, h2, by rw [inv_inv]; exact h1⟩
theorem isGrowthFunction_pow (hp : p.Prime) (hs : s ∈ HasLocalFactorNetwork (K := K) p) {z : K} (hz : Good p s z) (k : ℕ) :
    Good p s (z ^ k) := by
  induction k with
  | zero => simpa using growth_one hp
  | succ k ih => rw [pow_succ]; exact isGrowthFunction_mul2 hp hs ih hz
theorem isCongruentOneMod_zpow (hp : p.Prime) (hs : s ∈ HasLocalFactorNetwork (K := K) p) {z : K} (hz : Good p s z) (k : ℤ) :
    Good p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using isGrowthFunction_pow hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact growth_inv (isGrowthFunction_pow hp hs hz m)
theorem growth_prod2 (hp : p.Prime) (hs : s ∈ HasLocalFactorNetwork (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, Good p s (f i)) : Good p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using growth_one hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact isGrowthFunction_mul2 hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Good
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem exists_character_on_finset {p : ℕ} (hp : p.Prime) (rootSet2 : Finset K) (h0 : (0 : K) ∈ rootSet2)
    (hint : ∀ ν ∈ rootSet2, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ rootSet2 ↔ σ ν ∈ rootSet2) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ rootSet2, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ rootSet2, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ rootSet2, ∀ b ∈ rootSet2, a + b ∈ rootSet2 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ rootSet2, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ rootSet2, (c ν - 1) * (leftKer rootSet2 ν)⁻¹ ∈ HasLocalFactorNetwork (K := K) p ∧ ((c ν)⁻¹ - 1) * (leftKer rootSet2 ν)⁻¹ ∈ HasLocalFactorNetwork (K := K) p) := by
  classical
  obtain ⟨e, he0, heSpec, hNonzero⟩ := exists_additive_int_labeling rootSet2
  obtain ⟨x0, hxZero2, hx0Spec, hinj⟩ := exists_integral_separating_element (K := K)
  obtain ⟨D_one_pos, hDSpec, hD0⟩ := exists_int_clearing_inv_nodeProduct rootSet2 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ rootSet2.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨hNe33, hNuMem3⟩ := Finset.mem_erase.mp hν
    exact finite_solutions_prod_pow_eq_one (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr hx0Spec)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using hNonzero ν hNuMem3 hNe33))
  choose! T hUnionTerm using hT
  have hPNe : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hInjective : Function.Injective (fun j : ℕ => (p : K) * ((D_one_pos * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((D_one_pos * (j : ℤ) : ℤ) : K) = ((D_one_pos * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ hPNe h
    have h2 : D_one_pos * (j : ℤ) = D_one_pos * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ hDSpec h2
  obtain ⟨_, ⟨j, rfl⟩, hjNotMem⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective hInjective) ((rootSet2.erase 0).biUnion T)
  set m : ℤ := D_one_pos * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have hInvMem : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ HasLocalFactorNetwork (K := K) p :=
    fun σ => one_add_p_mul_inv_pIntegral hp m (algEquiv_mem_integralClosure σ hxZero2)
  have hsMem : s ∈ HasLocalFactorNetwork (K := K) p :=
    mem_pIntegral_of_integral hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have hFactorProp : ∀ σ : K ≃ₐ[ℚ] K, Good p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := hInvMem σ
    refine ⟨h1, ⟨σ x0, mem_pIntegral_of_integral hp (algEquiv_mem_integralClosure σ hxZero2), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, pIntegral_mul hp (pIntegral_neg (mem_pIntegral_of_integral hp (algEquiv_mem_integralClosure σ hxZero2))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have hCoeffSpec : ∀ ν, Good p s (c ν) := fun ν =>
    growth_prod2 hp hsMem _ _ fun σ _ => isCongruentOneMod_zpow hp hsMem (hFactorProp σ) _
  refine ⟨c, ?_, fun ν _ => (hCoeffSpec ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, heSpec _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (hInvMem σ).1]
  · intro ν hν hNe33 k hk hcPow
    have hTorsionPow : c ν ^ NumberField.Units.torsionOrder K = 1 := pow_torsionOrder_eq_one3 hk hcPow
    have hν' : ν ∈ rootSet2.erase 0 := Finset.mem_erase.mpr ⟨hNe33, hν⟩
    have hProdForm : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, hTorsionPow]
    exact hjNotMem (Finset.mem_biUnion.mpr ⟨ν, hν', hUnionTerm ν hν' s (fun σ => (hInvMem σ).1) hProdForm⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, hrEq⟩, ⟨r', hr', hrPrimeSpec⟩⟩ := hCoeffSpec ν
    have hD : (D_one_pos : K) * (leftKer rootSet2 ν)⁻¹ ∈ HasLocalFactorNetwork (K := K) p := mem_pIntegral_of_integral hp (hD0 ν hν)
    have key : ∀ r ∈ HasLocalFactorNetwork (K := K) p, (s * r) * (leftKer rootSet2 ν)⁻¹ ∈ HasLocalFactorNetwork (K := K) p := by
      intro r hr
      have : (s * r) * (leftKer rootSet2 ν)⁻¹ = ((p : K) * (j : K)) * r * ((D_one_pos : K) * (leftKer rootSet2 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact pIntegral_mul hp (pIntegral_mul hp (mem_pIntegral_of_integral hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [hrEq, add_sub_cancel_left]; exact key r hr
    · rw [hrPrimeSpec, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem smul_mulVec_assoc4 (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aeval_mulVec_of_eigenvector2 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [smul_mulVec_assoc4, hk, smul_smul]

def BoxInputIndex (rootSet2 : Finset K) (ν : K) : K[X] := C (leftKer rootSet2 ν)⁻¹ * Place2 rootSet2 ν

theorem eval_lagrangeIdempotent {rootSet2 : Finset K} {ν ν' : K} (hν' : ν' ∈ rootSet2) :
    (BoxInputIndex rootSet2 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold BoxInputIndex
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, eval_lagrangeBasis_self]; exact inv_mul_cancel₀ nodeProduct_ne_zero
  · rw [eval_mul, eval_lagrangeBasis_of_ne hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω rootSet2 : Finset K)
  (hDataZ : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ rootSet2)
include hDataZ hsub

theorem sum_aeval_lagrangeIdempotent_eq_one : ∑ ν ∈ rootSet2, aeval A (BoxInputIndex rootSet2 ν) = 1 := by
  have h := hDataZ (∑ ν ∈ rootSet2, BoxInputIndex rootSet2 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => eval_lagrangeIdempotent (hsub hν')),
      Finset.sum_ite_eq rootSet2 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem aeval_mul_boxInput (P : K[X]) {ν : K} (hν : ν ∈ rootSet2) :
    aeval A P * aeval A (BoxInputIndex rootSet2 ν) = P.eval ν • aeval A (BoxInputIndex rootSet2 ν) := by
  have h := hDataZ ((P - C (P.eval ν)) * BoxInputIndex rootSet2 ν) (fun ν' hν' => by
    rw [eval_mul, eval_lagrangeIdempotent (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem eq_sum_eigencomponents (x : Fin n → K) : x = ∑ ν ∈ rootSet2, aeval A (BoxInputIndex rootSet2 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, sum_aeval_lagrangeIdempotent_eq_one A Ω rootSet2 hDataZ hsub, Matrix.one_mulVec]

theorem aeval_mulVec_eigencomponent (P : K[X]) {ν : K} (hν : ν ∈ rootSet2) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (BoxInputIndex rootSet2 ν) *ᵥ x) = P.eval ν • (aeval A (BoxInputIndex rootSet2 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, aeval_mul_boxInput A Ω rootSet2 hDataZ hsub P hν, smul_mulVec_assoc4]

theorem mulVec_eigencomponent {ν : K} (hν : ν ∈ rootSet2) (x : Fin n → K) :
    A *ᵥ (aeval A (BoxInputIndex rootSet2 ν) *ᵥ x) = ν • (aeval A (BoxInputIndex rootSet2 ν) *ᵥ x) := by
  have := aeval_mulVec_eigencomponent A Ω rootSet2 hDataZ hsub X hν x
  simpa using this

theorem eigenvector_eq_zero_of_not_mem {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := hDataZ (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := aeval_mulVec_of_eigenvector2 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have hNonzero : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left hNonzero

theorem interpolant_preserves_bilinear (c : K → K) (hmul : ∀ a ∈ rootSet2, ∀ b ∈ rootSet2, a + b ∈ Ω → c (a + b) = c a * c b)
    (monoElt : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hDerivation3 : ∀ x y, A *ᵥ monoElt x y = monoElt (A *ᵥ x) y + monoElt x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (lagrangeInterpolant rootSet2 c) *ᵥ monoElt x y = monoElt (aeval A (lagrangeInterpolant rootSet2 c) *ᵥ x) (aeval A (lagrangeInterpolant rootSet2 c) *ᵥ y) := by
  set θ := aeval A (lagrangeInterpolant rootSet2 c)
  set π := fun ν => aeval A (BoxInputIndex rootSet2 ν)
  have hx := eq_sum_eigencomponents A Ω rootSet2 hDataZ hsub x
  have hy := eq_sum_eigencomponents A Ω rootSet2 hDataZ hsub y
  have hθπ : ∀ ν ∈ rootSet2, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [aeval_mulVec_eigencomponent A Ω rootSet2 hDataZ hsub _ hν, eval_lagrangeInterpolant c hν]
  have term : ∀ a ∈ rootSet2, ∀ b ∈ rootSet2, θ *ᵥ monoElt (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • monoElt (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ monoElt (π a *ᵥ x) (π b *ᵥ y) = (a + b) • monoElt (π a *ᵥ x) (π b *ᵥ y) := by
      rw [hDerivation3, mulVec_eigencomponent A Ω rootSet2 hDataZ hsub ha, mulVec_eigencomponent A Ω rootSet2 hDataZ hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [aeval_mulVec_of_eigenvector2 A _ _ _ hw, eval_lagrangeInterpolant c (hsub hab), hmul a ha b hb hab]
    · rw [eigenvector_eq_zero_of_not_mem A Ω rootSet2 hDataZ hsub hw hab]; simp
  have hBilinearSum : ∀ f g : K → Fin n → K, monoElt (∑ a ∈ rootSet2, f a) (∑ b ∈ rootSet2, g b) = ∑ a ∈ rootSet2, ∑ b ∈ rootSet2, monoElt (f a) (g b) := by
    intro f g
    rw [show monoElt (∑ a ∈ rootSet2, f a) = ∑ a ∈ rootSet2, monoElt (f a) from map_sum monoElt f rootSet2, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (monoElt (f a)) g rootSet2
  have e1 : θ *ᵥ monoElt x y = ∑ a ∈ rootSet2, ∑ b ∈ rootSet2, (c a * c b) • monoElt (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [hBilinearSum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : monoElt (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ rootSet2, ∑ b ∈ rootSet2, (c a * c b) • monoElt (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, hBilinearSum]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem interpolant_mul_inv_interpolant (c : K → K) (hc : ∀ ν ∈ rootSet2, c ν ≠ 0) :
    aeval A (lagrangeInterpolant rootSet2 c) * aeval A (lagrangeInterpolant rootSet2 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := hDataZ (lagrangeInterpolant rootSet2 c * lagrangeInterpolant rootSet2 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, eval_lagrangeInterpolant c (hsub hν), eval_lagrangeInterpolant _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem aeval_pow_mulVec_eq_self_iff (c : K → K) (h0 : (0 : K) ∈ rootSet2) (hc0 : c 0 = 1)
    (hNotRootUnity : ∀ ν ∈ rootSet2, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (lagrangeInterpolant rootSet2 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ rootSet2, μ ≠ 0 → aeval A (BoxInputIndex rootSet2 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (BoxInputIndex rootSet2 μ) * aeval A (lagrangeInterpolant rootSet2 c) ^ k = (c μ) ^ k • aeval A (BoxInputIndex rootSet2 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, aeval_mul_boxInput A Ω rootSet2 hDataZ hsub _ hμ, eval_pow, eval_lagrangeInterpolant c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, smul_mulVec_assoc4] at e2
      have e3 : ((c μ) ^ k - 1) • (aeval A (BoxInputIndex rootSet2 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr (hNotRootUnity μ hμ hμ0 k hk))
    have ha : a = aeval A (BoxInputIndex rootSet2 0) *ᵥ a := by
      conv_lhs => rw [eq_sum_eigencomponents A Ω rootSet2 hDataZ hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, mulVec_eigencomponent A Ω rootSet2 hDataZ hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (lagrangeInterpolant rootSet2 c) *ᵥ a = a := by
      rw [aeval_mulVec_of_eigenvector2 A _ a 0 (by rw [h, zero_smul]), eval_lagrangeInterpolant c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem mapMatrix_ofId_eq_map {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem aeval_map_algebraMap3 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← mapMatrix_ofId_eq_map, Polynomial.aeval_algHom_apply, mapMatrix_ofId_eq_map]

theorem aeval_eq_zero_of_vanishes_on_roots {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (hSplits : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set minpolyK := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have hMonic : minpolyK.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : minpolyK.roots.Nodup := nodup_roots hsep.map
  have hProdForm : minpolyK = (minpolyK.roots.map fun a => X - C a).prod := hSplits.eq_prod_roots_of_monic hMonic
  have hMinpoly3 : aeval (A.map (algebraMap ℚ K)) minpolyK = 0 := by
    rw [hfK, aeval_map_algebraMap3, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : minpolyK ∣ P := by
    rw [hProdForm]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, hMinpoly3, zero_mul]

theorem mem_roots_map_iff_galois {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem root_minpoly_int_isIntegral {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have hMinpoly3 : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map hMinpoly3, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : LieLattice2 n)

theorem ad_map_algebraMap (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [ad_apply2, Matrix.map_apply, map_sum, map_mul]

theorem ad_intCast5 (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [ad_apply2, Matrix.map_apply]

theorem rat_mem_pIntegral_of_not_dvd_den {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ HasLocalFactorNetwork (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem exists_prime_to_p_poly_lie_aut (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (hSquarefree5 : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with hF4
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr hSquarefree5
    | exact separable_iff_squarefree.mpr hSquarefree5
    | exact Polynomial.separable_iff_squarefree.mpr hSquarefree5
  have hMinpoly3 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with hInvariant22
  set rootSet2 : Finset K := insert 0 Ω with hOmegaNonneg
  have hsub : Ω ⊆ rootSet2 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ rootSet2 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ rootSet2 ↔ σ ν ∈ rootSet2 := by
    intro σ ν
    simp only [hOmegaNonneg, hInvariant22, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← mem_roots_map_iff_galois f hMinpoly3 σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ rootSet2, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact ad_intCast5 L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [hInvariant22, hF4] using h
      exact root_minpoly_int_isIntegral (ad L ℤ t) ν h'
  obtain ⟨c, hc0, hcMem, hcEq, hcInv, hcSpec4, hcR⟩ := exists_character_on_finset hp rootSet2 h0 hint hstab
  have hAuxCriterion : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ rootSet2, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = lagrangeInterpolant rootSet2 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (lagrangeInterpolant rootSet2 c').map (σ.toRingEquiv : K →+* K) = lagrangeInterpolant rootSet2 c' :=
      fun σ => map_lagrangeInterpolant_of_equivariant σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : lagrangeInterpolant rootSet2 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (lagrangeInterpolant rootSet2 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have hInvEquivariant : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ rootSet2, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, hcEq σ ν hν]
  obtain ⟨cPoly, hcPoly⟩ := hAuxCriterion c hcEq
  obtain ⟨invPoly, hInvPoly⟩ := hAuxCriterion _ hInvEquivariant
  have hMemCriterion : ∀ c' : K → K, (∀ ν ∈ rootSet2, (c' ν - 1) * (leftKer rootSet2 ν)⁻¹ ∈ HasLocalFactorNetwork (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = lagrangeInterpolant rootSet2 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply not_dvd_den_of_rat_pIntegral (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (lagrangeInterpolant rootSet2 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [lagrangeInterpolant, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine pIntegral_add hp ?_ (pIntegral_sum hp _ _ fun ν hν => pIntegral_mul hp (hc' ν hν) (mem_pIntegral_of_integral hp ?_))
    · split_ifs
      · exact mem_pIntegral_of_integral hp (one_mem _)
      · exact mem_pIntegral_of_integral hp (zero_mem _)
    · have hl := lagrangeBasis_mem_lifts (rootSet2 := rootSet2) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have hDataZ := aeval_eq_zero_of_vanishes_on_roots (K := K) A hsep (SplittingField.splits f)
  set mappedA := A.map (algebraMap ℚ K) with hMappedADef
  have hAK : mappedA = ad L K (fun i => (t i : K)) := by
    rw [hMappedADef, hA, ad_map_algebraMap]; congr 1 <;> (try funext i) <;> (try simp)
  let monoElt : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [ad_add, Matrix.add_mulVec])
      (fun a x y => by simp only [ad_smul]; exact smul_mulVec_assoc4 a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have hMonoEq : ∀ x y, monoElt x y = ad L K x *ᵥ y := fun x y => rfl
  have hDerivation3 : ∀ x y, mappedA *ᵥ monoElt x y = monoElt (mappedA *ᵥ x) y + monoElt x (mappedA *ᵥ y) := by
    intro x y
    simp only [hMonoEq]
    rw [hAK, ad_bracket_eq_commutator2, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ rootSet2, ∀ b ∈ rootSet2, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => hcInv a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ rootSet2, ∀ b ∈ rootSet2, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [hcInv a ha b hb (hsub hab), mul_inv]
  have hCastInj : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have hMapMulVec : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have hAevalC : (aeval A cPoly).map (algebraMap ℚ K) = aeval mappedA (lagrangeInterpolant rootSet2 c) := by
    rw [← hcPoly, hMappedADef, aeval_map_algebraMap3]
  have hAevalInv : (aeval A invPoly).map (algebraMap ℚ K) = aeval mappedA (lagrangeInterpolant rootSet2 (fun ν => (c ν)⁻¹)) := by
    rw [← hInvPoly, hMappedADef, aeval_map_algebraMap3]
  have hMapAeval : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = lagrangeInterpolant rootSet2 c' →
      (∀ a ∈ rootSet2, ∀ b ∈ rootSet2, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply hCastInj
    have hAevalQ : (aeval A q).map (algebraMap ℚ K) = aeval mappedA (lagrangeInterpolant rootSet2 c') := by rw [← hq, hMappedADef, aeval_map_algebraMap3]
    simp only [hMapMulVec, ad_map_algebraMap, hAevalQ]
    have := interpolant_preserves_bilinear mappedA Ω rootSet2 hDataZ hsub c' hm monoElt hDerivation3 (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [hMonoEq] at this
    rw [this]
  have hEvalZero : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = lagrangeInterpolant rootSet2 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      eval_lagrangeInterpolant c' h0, h1]
  refine ⟨cPoly, invPoly, ?_, hEvalZero cPoly c hcPoly hc0, hEvalZero invPoly _ hInvPoly (by simp [hc0]),
    hMemCriterion c (fun ν hν => (hcR ν hν).1) cPoly hcPoly, hMemCriterion _ (fun ν hν => (hcR ν hν).2) invPoly hInvPoly,
    hMapAeval cPoly c hcPoly hmul, hMapAeval invPoly _ hInvPoly hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, hAevalC, hAevalInv, interpolant_mul_inv_interpolant mappedA Ω rootSet2 hDataZ hsub c hcMem, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← hCastInj.eq_iff, ← hCastInj.eq_iff (b := 0)]
    simp only [hMapMulVec, Matrix.map_pow, hAevalC]
    have := aeval_pow_mulVec_eq_self_iff mappedA Ω rootSet2 hDataZ hsub c h0 hc0 hcSpec4 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [hMappedADef] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_zero2 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem ad_single_one (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = structureMatrix L R l := by
  rw [ad_eq_sum_smul_structMatrix]; simp [Pi.single_apply]

theorem dot_killing_eq_trace_ad (a b : Fin n → ℝ) : a ⬝ᵥ (killingMatrix2 L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [ad_eq_sum_smul_structMatrix, ad_eq_sum_smul_structMatrix, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, killingMatrix_apply_eq_trace, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem conj_killing_apply_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * killingMatrix2 L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← dot_killing_eq_trace_ad]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem map_mul_realCast (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem realCast_intertwines_ad (θ : Matrix (Fin n) (Fin n) ℚ) (hEquivariant12 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set thetaReal2 := θ.map rR
  have hb : ∀ i, thetaReal2 * structureMatrix L ℝ i = ad L ℝ (fun k => thetaReal2 k i) * thetaReal2 := by
    intro i
    have h := congrArg (fun M => M.map rR) (hEquivariant12 (Pi.single i 1))
    simp only [map_mul_realCast, ad_map_algebraMap] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => thetaReal2 k i := by
      funext k; simp [thetaReal2, Matrix.mulVec_single_one]
    rw [e1, e2, ad_single_one] at h
    exact h
  have hMulVecSum : thetaReal2 *ᵥ x = ∑ i, x i • (fun k => thetaReal2 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [ad_eq_sum_smul_structMatrix L ℝ x, hMulVecSum, ad_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_smul, mul_smul_comm, smul_mul_assoc, hb]

theorem conj_pow2 (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem map_mulVec_mem_periodPoints (θ β : Matrix (Fin n) (Fin n) ℚ) (hMulOne : θ * β = 1) (hRevMul : β * θ = 1)
    (hEquivariant12 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (hIndexJ : J ∈ periodPoints2 L) :
    θ.map rR *ᵥ J ∈ periodPoints2 L := by
  set thetaReal2 := θ.map rR with hThetaReal
  set realInverse := β.map rR with hBetaDef5
  have h1 : thetaReal2 * realInverse = 1 := by rw [hThetaReal, hBetaDef5, ← map_mul_realCast, hMulOne, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : realInverse * thetaReal2 = 1 := by rw [hThetaReal, hBetaDef5, ← map_mul_realCast, hRevMul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (thetaReal2 *ᵥ x) = thetaReal2 * ad L ℝ x * realInverse := by
    intro x
    calc ad L ℝ (thetaReal2 *ᵥ x) = ad L ℝ (thetaReal2 *ᵥ x) * (thetaReal2 * realInverse) := by rw [h1, Matrix.mul_one]
      _ = thetaReal2 * ad L ℝ x * realInverse := by rw [← Matrix.mul_assoc, ← realCast_intertwines_ad      L θ hEquivariant12 x]
  have hK : thetaReal2ᵀ * killingMatrix2 L ℝ * thetaReal2 = killingMatrix2 L ℝ := by
    ext i j
    rw [conj_killing_apply_eq_trace, killingMatrix_apply_eq_trace]
    have e : ∀ l, (fun k => thetaReal2 k l) = thetaReal2 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, ad_single_one, ad_single_one]
    have : thetaReal2 * structureMatrix L ℝ i * realInverse * (thetaReal2 * structureMatrix L ℝ j * realInverse) = thetaReal2 * (structureMatrix L ℝ i * structureMatrix L ℝ j * realInverse) := by
      calc thetaReal2 * structureMatrix L ℝ i * realInverse * (thetaReal2 * structureMatrix L ℝ j * realInverse) = thetaReal2 * structureMatrix L ℝ i * (realInverse * thetaReal2) * structureMatrix L ℝ j * realInverse := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hThetaComm : killingMatrix2 L ℝ * thetaReal2 = realInverseᵀ * killingMatrix2 L ℝ := by
    calc killingMatrix2 L ℝ * thetaReal2 = (thetaReal2 * realInverse)ᵀ * (killingMatrix2 L ℝ * thetaReal2) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = realInverseᵀ * (thetaReal2ᵀ * killingMatrix2 L ℝ * thetaReal2) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = realInverseᵀ * killingMatrix2 L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := hIndexJ
  refine ⟨?_, ?_⟩
  · rw [hconj, conj_pow2 _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, conj_pow2 _ _ _ h1 h2]
    have e : -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • (thetaReal2 * ad L ℝ J ^ 2 * realInverse))) =
        realInverseᴴ * (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * realInverse := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (thetaReal2 * ad L ℝ J ^ 2 * realInverse) =
          thetaReal2 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * realInverse := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hThetaComm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => thetaReal2 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem map_mem_domain_of_fixed (y₀ y : Fin n → ℝ) (hy : y ∈ hermitianDomain2 L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (hMapsTo10 : ∀ J ∈ periodPoints2 L, F J ∈ periodPoints2 L) (hfix : F y = y) : ∀ y' ∈ hermitianDomain2 L y₀, F y' ∈ hermitianDomain2 L y₀ := by
  intro y' hy'
  have hd : hermitianDomain2 L y₀ = connectedComponentIn (periodPoints2 L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ periodPoints2 L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (periodPoints2 L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (periodPoints2 L) y ⊆ periodPoints2 L := by
    rintro _ ⟨z, hz, rfl⟩; exact hMapsTo10 z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (periodPoints2 L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem squarefree_minpoly_of_ad_kills_point (y : Fin n → ℝ) (hy : y ∈ periodPoints2 L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set mappedA2 := A.map rR with hAdDef
  have hAdEq3 : mappedA2 = ad L ℝ (fun i => (t i : ℝ)) := by rw [hAdDef, ad_map_algebraMap]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : mappedA2 * ad L ℝ y = ad L ℝ y * mappedA2 := by
    have h := ad_bracket_eq_commutator2 L ℝ y (fun i => (t i : ℝ))
    rw [ht, ad_zero2] at h
    rw [hAdEq3]; exact (sub_eq_zero.mp h.symm).symm
  have hSkew : mappedA2ᵀ * G = -(G * mappedA2) := by
    have hk := ad_transpose_mul_killing L ℝ (fun i => (t i : ℝ))
    rw [← hAdEq3] at hk
    have hComm : mappedA2 * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * mappedA2 := by
      have hc : Commute mappedA2 (ad L ℝ y) := hcomm
      exact (Commute.one_right mappedA2).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, hComm, Matrix.mul_assoc]
    exact neg_neg _
  apply squarefree_minpoly_of_sq_kernel
  intro r v hWitness
  have hAevalMap : (aeval A r).map rR = aeval mappedA2 r := by
    rw [hAdDef, ← aeval_map_algebraMap3 (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have hMapMulVec : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) hWitness
  simp only [hMapMulVec, hAevalMap, map_zero] at hv'
  have := aeval_mulVec_eq_zero_of_sq_zero G mappedA2 hG hSkew r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [hMapMulVec, hAevalMap]
  ext i; simpa using congrFun this i

end Dom

end PureShimura2.TangentSymplecticCorrespondence.SemisimpleCongruenceAutomorphism

namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix Polynomial

theorem exists_primeToP_semisimple_automorphism : CoprimeTorsionKernelCriterion := by
  intro D p hp y hy t ht2
  classical
  set A := ad D.L ℚ (matrixCentralizer t) with hA
  have hAEq : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have hyMem : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  have hCastEq : (fun i => (algebraMap ℚ ℝ) (matrixCentralizer t i)) = fun i => (t i : ℝ) := by funext i; simp [matrixCentralizer]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := ht2
    simp only [LinearGroup.IsKilledByAd] at h
    have e : countable_algebraicClosure_rat (matrixCentralizer t) = fun i => (t i : ℝ) := by funext i; simp [countable_algebraicClosure_rat, matrixCentralizer]
    rwa [e] at h
  have hSquarefree5 := SemisimpleCongruenceAutomorphism.squarefree_minpoly_of_ad_kills_point D.L y hyMem t ht
  obtain ⟨g, g', hMulOne, hg0, hgInv, hgPrimeSpec, hgBound, hEquivariant12, hgSpec7, hfix⟩ := SemisimpleCongruenceAutomorphism.exists_prime_to_p_poly_lie_aut D.L p hp t hSquarefree5
  have hRevMul : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp hMulOne
  have hDenCoprime : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ SemisimpleCongruenceAutomorphism.HasLocalFactorNetwork (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine SemisimpleCongruenceAutomorphism.pIntegral_sum hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine SemisimpleCongruenceAutomorphism.pIntegral_mul hp (SemisimpleCongruenceAutomorphism.rat_mem_pIntegral_of_not_dvd_den (hq k)) (SemisimpleCongruenceAutomorphism.mem_pIntegral_of_integral hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [hAEq, SemisimpleCongruenceAutomorphism.ad_intCast5]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact SemisimpleCongruenceAutomorphism.not_dvd_den_of_rat_pIntegral hp _ hmem
    | exact SemisimpleCongruenceAutomorphism.not_dvd_den_of_rat_pIntegral hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have hCoprime : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have hDenOne : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := SemisimpleCongruenceAutomorphism.exists_int_mul_of_den_dvd2 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have hThetaDen : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have hBetaDen : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have hMatrix : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have hAy : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, SemisimpleCongruenceAutomorphism.ad_map_algebraMap, SemisimpleCongruenceAutomorphism.ad_mulVec_anticomm, hCastEq, ht, neg_zero]
  have hFixed : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← SemisimpleCongruenceAutomorphism.aeval_map_algebraMap3, SemisimpleCongruenceAutomorphism.aeval_mulVec_of_eigenvector2 _ _ y 0 (by rw [hAy, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have hInvFixed : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨hMatrix M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact SemisimpleCongruenceAutomorphism.map_mem_domain_of_fixed D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J hIndexJ => SemisimpleCongruenceAutomorphism.map_mulVec_mem_periodPoints D.L M M' h1 h2 (hMatrix M hM) J hIndexJ) (by rw [hMq]; exact hFixed q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, hInvFixed θ β g rfl hg0 hMulOne hRevMul hEquivariant12, β, hInvFixed β θ g' rfl hgInv hRevMul hMulOne hgSpec7, hRevMul, hMulOne,
    fun i j => ⟨hDenOne _ _ (hThetaDen i j), hDenOne _ _ (hBetaDen j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨hCoprime _ (hDenCoprime g hgPrimeSpec i j), hCoprime _ (hDenCoprime g' hgBound i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end PureShimura2.TangentSymplecticCorrespondence
