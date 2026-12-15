/- Reading edition
Establishes coefficient recovery and injectivity for homogeneous binary forms under
dehomogenization and uses homogenization to transfer divisibility and greatest common
divisor degree bounds.
-/

import Mathlib

noncomputable section

namespace ArithBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def dehomogenize : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem weight_one_fin_two4 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem exponent_sum_eq_degree {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  weight_one_fin_two4 m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeff_zero_of_exponent_sum_ne {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (exponent_sum_eq_degree hP h)

private theorem support_eq_of_coordinate_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := exponent_sum_eq_degree hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem card_support_le_degree_add_one {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := exponent_sum_eq_degree hc hm; simp; omega)
    fun m hm m' hm' h ↦ support_eq_of_coordinate_eq hc (exponent_sum_eq_degree hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem coeff_dehomogenize_eq_sum (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [dehomogenize, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem coeff_dehomogenize_of_degree_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (dehomogenize P).coeff (m 1) = P.coeff m := by
  rw [coeff_dehomogenize_eq_sum, Finset.sum_eq_single m
    (fun b hb hNotMem19 ↦ ite_eq_right fun h ↦ hNotMem19 (support_eq_of_coordinate_eq hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem exists_coeff_eq_dehomogenize_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (dehomogenize P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := coeff_dehomogenize_of_degree_eq hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [coeff_dehomogenize_eq_sum, coeff_zero_of_exponent_sum_ne hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := exponent_sum_eq_degree hP hb
    omega

theorem eq_of_dehomogenize_eq2 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : dehomogenize P = dehomogenize Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_dehomogenize_of_degree_eq hP m hm,
      ← coeff_dehomogenize_of_degree_eq hQ m hm, h]
  · rw [coeff_zero_of_exponent_sum_ne hP hm, coeff_zero_of_exponent_sum_ne hQ hm]

theorem eval_zero_one_eq_coeff_dehomogenize {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (dehomogenize P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_dehomogenize_eq_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := exponent_sum_eq_degree hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem nat_degree_dehomogenize_le_total_degree (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_dehomogenize_eq_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem map_dehomogenize {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).map f = dehomogenize (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp dehomogenize)
    (g := dehomogenize.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [dehomogenize]) fun i ↦ by fin_cases i <;> simp [dehomogenize]) P

end

section
variable {K : Type} [Field K]

theorem total_degree_le_nat_degree_dehomogenize {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (hPairZeroOne : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (dehomogenize h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [eval_zero_one_eq_coeff_dehomogenize hΔ] at hPairZeroOne
  have hNonzero : h * q ≠ 0 := by rintro h0; simp [h0] at hPairZeroOne
  have hIndexWeightEq : (dehomogenize (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_dehomogenize_le_total_degree _).trans hΔ.totalDegree_le)
      hPairZeroOne
  have hTotalDegree := hΔ.totalDegree hNonzero
  have hne' : dehomogenize (h * q) ≠ 0 := by rintro h0; simp [h0] at hPairZeroOne
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hNonzero)
    (right_ne_zero_of_mul hNonzero)] at hTotalDegree
  rw [map_mul] at hIndexWeightEq hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hIndexWeightEq
  have := nat_degree_dehomogenize_le_total_degree h
  have := nat_degree_dehomogenize_le_total_degree q
  omega

def homogenize2 (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem homogenize_is_homogeneous (k : ℕ) (g : K[X]) : (homogenize2 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem dehomogenize_homogenize {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    dehomogenize (homogenize2 k g) = g := by
  rw [homogenize2, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [dehomogenize, C_mul_X_pow_eq_monomial]

theorem homogenize_dvd_of_dvd_dehomogenize3 {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ dehomogenize P) : homogenize2 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : dehomogenize P = 0
  · rw [eq_of_dehomogenize_eq2 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have hIndexWeightEq : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (nat_degree_dehomogenize_le_total_degree P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenize2 r.natDegree r,
    eq_of_dehomogenize_eq2 hP ?_ ?_⟩
  · convert (homogenize_is_homogeneous _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (homogenize_is_homogeneous _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, dehomogenize_homogenize le_rfl, dehomogenize_homogenize le_rfl,
      hr]
    simp [dehomogenize]

theorem nat_degree_gcd_dehomogenize_add_lt [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (hNonzero : dehomogenize Δ ≠ 0) :
    (gcd (dehomogenize Φ) (dehomogenize Δ)).natDegree + c < μ := by
  set g := gcd (dehomogenize Φ) (dehomogenize Δ)
  have hg0 : g ≠ 0 := fun h ↦ hNonzero ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : homogenize2 g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← dehomogenize_homogenize (le_refl g.natDegree), h, map_zero]
  have := hR _ (homogenize_dvd_of_dvd_dehomogenize3 hΔ (gcd_dvd_right _ _)) (homogenize_dvd_of_dvd_dehomogenize3 hΦ (gcd_dvd_left _ _))
  rwa [(homogenize_is_homogeneous g.natDegree g).totalDegree hne'] at this

end

section

theorem is_homogeneous_of_map_injective {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem eval_scaled_of_is_homogeneous {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← exponent_sum_eq_degree hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem pderiv_is_homogeneous {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem aeval_one_X_eq_dehomogenize (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = dehomogenize p :=
  rfl

theorem coeff_aeval_one_X_eq_sum_filter (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [aeval_one_X_eq_dehomogenize, coeff_dehomogenize_eq_sum, Finset.sum_filter, eq_comm]

theorem coeff_aeval_X_one_eq_sum_filter (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem support_eq_of_coord_eq {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (heMem2 : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  support_eq_of_coordinate_eq hp (exponent_sum_eq_degree hp heMem2) he i h

theorem sum_coeff_filter_eq_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (support_eq_of_coord_eq hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem coeff_aeval_one_X_eq_zero_or_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (exists_coeff_eq_dehomogenize_coeff hp k)

theorem coeff_aeval_one_X_degree {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := coeff_dehomogenize_of_degree_eq hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem aeval_X_one_ne_zero {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, coeff_aeval_X_one_eq_sum_filter,
    sum_coeff_filter_eq_coeff hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem nat_degree_aeval_X_one_le {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_aeval_X_one_eq_sum_filter]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := exponent_sum_eq_degree hp he.1
  omega

end

section

theorem eval_aeval_X_one {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem aeval_aeval_one_X {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end ArithBounds
