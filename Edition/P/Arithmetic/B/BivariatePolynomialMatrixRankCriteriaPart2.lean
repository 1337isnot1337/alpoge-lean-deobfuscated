/- Reading edition
Encodes bounded bivariate polynomial pairs as coefficient vectors, identifies two matrix
kernels with polynomial equations and applies rank and nullity to derive rank criteria.
-/

import P.Arithmetic.F.FactorizationDetectionMatricesPart2

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma specialized_coeff_add (P Q : R[X][X]) (e : ℕ × ℕ) : bivariateCoeff2 (P + Q) e = bivariateCoeff2 P e + bivariateCoeff2 Q e := by
  simp [bivariateCoeff2]

lemma specialized_coeff_neg (P : R[X][X]) (e : ℕ × ℕ) : bivariateCoeff2 (-P) e = -bivariateCoeff2 P e := by
  simp [bivariateCoeff2]

lemma specialized_coeff_zero (e : ℕ × ℕ) : bivariateCoeff2 (0 : R[X][X]) e = 0 := by
  simp [bivariateCoeff2]

lemma specialized_coeff_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff2 (∑ i ∈ s, f i) e = ∑ i ∈ s, bivariateCoeff2 (f i) e := by
  simp [bivariateCoeff2]

lemma specialized_coeff_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) : bivariateCoeff2 (C (C c) * P) e = c * bivariateCoeff2 P e := by
  simp [bivariateCoeff2, coeff_C_mul]

lemma specialized_coeff_monomial (e f : ℕ × ℕ) : bivariateCoeff2 (bivariateMonomial2 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [bivariateCoeff2, bivariateMonomial2, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma box_index_injective (A T : ℕ) : Function.Injective (bidegreeIndex A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [bidegreeIndex, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma bidegree_index_bounds (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (bidegreeIndex A T k).1 ≤ A ∧ (bidegreeIndex A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma exists_box_index {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, bidegreeIndex A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [bidegreeIndex]⟩

def polynomialOfBoxVector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * bivariateMonomial2 (bidegreeIndex A T k)

lemma coeff_box_vector_eq_sum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    bivariateCoeff2 (polynomialOfBoxVector A T v) e = ∑ k, if bidegreeIndex A T k = e then v k else 0 := by
  simp only [polynomialOfBoxVector, specialized_coeff_sum, specialized_coeff_const_mul, specialized_coeff_monomial, mul_ite, mul_one, mul_zero]

lemma coeff_box_vector_at_index (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    bivariateCoeff2 (polynomialOfBoxVector A T v) (bidegreeIndex A T k) = v k := by
  rw [coeff_box_vector_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(box_index_injective A T).ne hl]
  · simp

lemma coeff_box_vector_outside {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : bivariateCoeff2 (polynomialOfBoxVector A T v) e = 0 := by
  rw [coeff_box_vector_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact bidegree_index_bounds A T k

lemma bidegree_iff_coeff_bounds {A T : ℕ} {P : R[X][X]} :
    bidegreeAtMost A T P ↔ ∀ e : ℕ × ℕ, bivariateCoeff2 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [bivariateCoeff2, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma bidegree_polynomial_of_box_vector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : bidegreeAtMost A T (polynomialOfBoxVector A T v) :=
  bidegree_iff_coeff_bounds.mpr fun _ he => by_contra fun h => he (coeff_box_vector_outside v h)

lemma polynomial_of_box_coeffs {A T : ℕ} {P : R[X][X]} (hP : bidegreeAtMost A T P) :
    polynomialOfBoxVector A T (fun k => bivariateCoeff2 P (bidegreeIndex A T k)) = P := by
  ext i j
  change bivariateCoeff2 _ (i, j) = bivariateCoeff2 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_box_index (e := (i, j)) h.1 h.2
    rw [← hk, coeff_box_vector_at_index]
  · rw [coeff_box_vector_outside _ h]
    by_contra hc
    exact h (bidegree_iff_coeff_bounds.mp hP (i, j) (Ne.symm hc))

lemma eq_zero_of_box_coeffs_zero {A T : ℕ} {P : R[X][X]} (hP : bidegreeAtMost A T P)
    (h : ∀ k, bivariateCoeff2 P (bidegreeIndex A T k) = 0) : P = 0 := by
  rw [← polynomial_of_box_coeffs hP]
  simp [h, polynomialOfBoxVector]

private lemma bidegreeAtMost.mono {A T A' T' : ℕ} {P : R[X][X]} (h : bidegreeAtMost A T P) (hA : A ≤ A') (hT : T ≤ T') :
    bidegreeAtMost A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma bidegree_zero {A T : ℕ} : bidegreeAtMost A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma bidegreeAtMost.const_mul3 {A T : ℕ} {P : R[X][X]} (c : R) (hP : bidegreeAtMost A T P) : bidegreeAtMost A T (C (C c) * P) :=
  bidegree_iff_coeff_bounds.mpr fun e he => bidegree_iff_coeff_bounds.mp hP e (by rw [specialized_coeff_const_mul] at he; exact right_ne_zero_of_mul he)

private lemma bidegreeAtMost.add {A T : ℕ} {P Q : R[X][X]} (hP : bidegreeAtMost A T P) (hQ : bidegreeAtMost A T Q) : bidegreeAtMost A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma bidegreeAtMost.neg2 {A T : ℕ} {P : R[X][X]} (hP : bidegreeAtMost A T P) : bidegreeAtMost A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma bidegreeAtMost.sub2 {A T : ℕ} {P Q : R[X][X]} (hP : bidegreeAtMost A T P) (hQ : bidegreeAtMost A T Q) : bidegreeAtMost A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg2

private lemma bidegreeAtMost.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : bidegreeAtMost A T P) (hQ : bidegreeAtMost A' T' Q) :
    bidegreeAtMost (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma bidegreeAtMost.derivative2 {A T : ℕ} {P : R[X][X]} (hP : bidegreeAtMost A T P) : bidegreeAtMost (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma coeff_inner_derivative4 (u : R[X][X]) (j : ℕ) : (inner_derivative u).coeff j = derivative (u.coeff j) := by
  simp only [inner_derivative, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma bidegreeAtMost.inner_derivative {A T : ℕ} {P : R[X][X]} (hP : bidegreeAtMost A T P) : bidegreeAtMost A T (inner_derivative P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_inner_derivative4, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [coeff_inner_derivative4]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma inner_derivative_add (P Q : R[X][X]) : inner_derivative (P + Q) = inner_derivative P + inner_derivative Q := by
  ext1 j; simp [coeff_inner_derivative4]

lemma inner_derivative_const_mul (c : R) (P : R[X][X]) : inner_derivative (C (C c) * P) = C (C c) * inner_derivative P := by
  ext1 j; simp [coeff_inner_derivative4, coeff_C_mul]

lemma differential_operator_add (G P Q : R[X][X]) : derivationNumerator G (P + Q) = derivationNumerator G P + derivationNumerator G Q := by
  simp only [derivationNumerator, curveDerivation, inner_derivative_add, derivative_add]; ring

lemma differential_operator_const_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivationNumerator G (C (C c) * P) = C (C c) * derivationNumerator G P := by
  simp only [derivationNumerator, curveDerivation, inner_derivative_const_mul, derivative_C_mul]; ring

lemma differential_operator_linear_sum (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivationNumerator G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivationNumerator G (m k) := by
  classical
  refine Finset.induction_on s (by simp [derivationNumerator, curveDerivation, inner_derivative]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, differential_operator_add, differential_operator_const_mul, ih]

lemma differential_operator_derivative (G : R[X][X]) : derivationNumerator G (derivative G) = 0 := by
  simp [derivationNumerator]

lemma specialized_coeff_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff2 (P.map (mapRingHom φ)) e = φ (bivariateCoeff2 P e) := by
  simp [bivariateCoeff2, coeff_map]

lemma map_inner_derivative {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (inner_derivative u).map (mapRingHom φ) = inner_derivative (u.map (mapRingHom φ)) := by
  ext1 j
  simp [coeff_inner_derivative4, coeff_map, derivative_map]

lemma map_differential_operator {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivationNumerator G u).map (mapRingHom φ) = derivationNumerator (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [derivationNumerator, curveDerivation, Polynomial.map_sub, Polynomial.map_mul, map_inner_derivative, ← derivative_map]

lemma map_bivariate_monomial2 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (bivariateMonomial2 e : R[X][X]).map (mapRingHom φ) = bivariateMonomial2 e := by
  simp [bivariateMonomial2]

lemma map_fin_add_cases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma map_differential_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (differentialMatrix a N G).map φ = differentialMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, differentialMatrix]
  rw [← specialized_coeff_map]
  erw [map_fin_add_cases]
  simp only [map_differential_operator, map_bivariate_monomial2, Polynomial.map_neg, Polynomial.map_mul]

lemma map_derivative_relation_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (syzygyMatrix a N G).map φ = syzygyMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, syzygyMatrix]
  rw [← specialized_coeff_map]
  erw [map_fin_add_cases]
  simp only [map_bivariate_monomial2, Polynomial.map_mul, derivative_map]

def pairCoeffVector (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => bivariateCoeff2 u (bidegreeIndex A T k)) (fun k => bivariateCoeff2 w (bidegreeIndex A' T' k))

def decodeLeftPolynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  polynomialOfBoxVector A T fun k => v (Fin.castAdd _ k)

def decodeRightPolynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  polynomialOfBoxVector A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma decode_left_pair_coeff_vector {u : R[X][X]} (w : R[X][X]) (hu : bidegreeAtMost A T u) :
    decodeLeftPolynomial A T A' T' (pairCoeffVector A T A' T' u w) = u := by
  simp only [decodeLeftPolynomial, pairCoeffVector, Fin.addCases_left]
  exact polynomial_of_box_coeffs hu

lemma decode_right_pair_coeff_vector (u : R[X][X]) {w : R[X][X]} (hw : bidegreeAtMost A' T' w) :
    decodeRightPolynomial A T A' T' (pairCoeffVector A T A' T' u w) = w := by
  simp only [decodeRightPolynomial, pairCoeffVector, Fin.addCases_right]
  exact polynomial_of_box_coeffs hw

lemma pair_coeff_vector_decode (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    pairCoeffVector A T A' T' (decodeLeftPolynomial A T A' T' v) (decodeRightPolynomial A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [pairCoeffVector, decodeLeftPolynomial, decodeRightPolynomial, coeff_box_vector_at_index]

lemma smul_pair_coeff_vector (c : R) (u w : R[X][X]) :
    c • pairCoeffVector A T A' T' u w = pairCoeffVector A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pairCoeffVector, specialized_coeff_const_mul]

lemma pair_coeff_vector_zero : pairCoeffVector A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pairCoeffVector, specialized_coeff_zero]

lemma pair_coeff_vector_injective_on_box {u w u' w' : R[X][X]} (hu : bidegreeAtMost A T u) (hw : bidegreeAtMost A' T' w) (hu' : bidegreeAtMost A T u')
    (hw' : bidegreeAtMost A' T' w') (h : pairCoeffVector A T A' T' u w = pairCoeffVector A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← decode_left_pair_coeff_vector w hu, h, decode_left_pair_coeff_vector w' hu'],
    by rw [← decode_right_pair_coeff_vector u hw, h, decode_right_pair_coeff_vector u' hw']⟩

lemma bidegree_decode_left (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bidegreeAtMost A T (decodeLeftPolynomial A T A' T' v) :=
  bidegree_polynomial_of_box_vector _ _ _

lemma bidegree_decode_right (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bidegreeAtMost A' T' (decodeRightPolynomial A T A' T' v) :=
  bidegree_polynomial_of_box_vector _ _ _

end Pair

lemma differential_matrix_mul_vec (a N : ℕ) (G : R[X][X]) (v : Fin (differentialColumnCount a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (differentialMatrix a N G).mulVec v o = bivariateCoeff2 (derivationNumerator G (decodeLeftPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * decodeRightPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) (bidegreeIndex (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), differentialMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [differentialMatrix, Fin.addCases_left, Fin.addCases_right, decodeLeftPolynomial, decodeRightPolynomial, polynomialOfBoxVector, differential_operator_linear_sum,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, specialized_coeff_add, specialized_coeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [specialized_coeff_const_mul, mul_comm]
  · rw [mul_left_comm G, specialized_coeff_neg, specialized_coeff_neg, specialized_coeff_const_mul]
    ring

lemma derivative_relation_matrix_mul_vec (a N : ℕ) (G : R[X][X]) (v : Fin (syzygyColumnCount a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (syzygyMatrix a N G).mulVec v o = bivariateCoeff2 (decodeLeftPolynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
      decodeRightPolynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (bidegreeIndex (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), syzygyMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [syzygyMatrix, Fin.addCases_left, Fin.addCases_right, decodeLeftPolynomial, decodeRightPolynomial, polynomialOfBoxVector, Finset.sum_mul,
    mul_assoc, specialized_coeff_add, specialized_coeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [specialized_coeff_const_mul, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma differential_relation_iff (G u w : K[X][X]) : DifferentialRelation G u w ↔ derivationNumerator G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma bidegree_differential_residual (hG : bidegreeAtMost N (a * N) G) {u w : K[X][X]} (hu : bidegreeAtMost (N - 1) (a * N) u)
    (hw : bidegreeAtMost (2 * N) (2 * a * N) w) : bidegreeAtMost (3 * N) (3 * a * N) (derivationNumerator G u - G * w) := by
  have hg := hG.derivative2
  have hGSpec := hG.inner_derivative
  have hgt := hg.inner_derivative
  have hdu : bidegreeAtMost (2 * N) (2 * a * N) (curveDerivation G u) :=
    ((hg.mul hu.inner_derivative).mono (by omega) (le_of_eq (by ring))).sub2
      ((hGSpec.mul hu.derivative2).mono (by omega) (le_of_eq (by ring)))
  have hGDerivRel : bidegreeAtMost (2 * N) (2 * a * N) (curveDerivation G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).sub2
      ((hGSpec.mul hg.derivative2).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).sub2
    ((hu.mul hGDerivRel).mono (by omega) (le_of_eq (by ring)))).sub2 ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma bidegree_derivative_combination (hG : bidegreeAtMost N (a * N) G) {x y : K[X][X]} (hx : bidegreeAtMost (N - 1) (a * N) x)
    (hy : bidegreeAtMost (N - 1) (a * N) y) : bidegreeAtMost (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.derivative2).mono (by omega) (le_of_eq (by ring)))

lemma differential_matrix_kernel_iff (hG : bidegreeAtMost N (a * N) G) (v : Fin (differentialColumnCount a N) → K) :
    (differentialMatrix a N G).mulVec v = 0 ↔ DifferentialRelation G (decodeLeftPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (decodeRightPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [differential_relation_iff]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := bidegree_decode_left (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := bidegree_decode_right (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := bidegree_differential_residual hG hu hw
    refine eq_zero_of_box_coeffs_zero hP fun o => ?_
    rw [← differential_matrix_mul_vec, h, Pi.zero_apply]
  · intro h
    funext o
    rw [differential_matrix_mul_vec, sub_eq_zero.mpr h, specialized_coeff_zero, Pi.zero_apply]

lemma derivative_relation_kernel_iff (hG : bidegreeAtMost N (a * N) G) (v : Fin (syzygyColumnCount a N) → K) :
    (syzygyMatrix a N G).mulVec v = 0 ↔ decodeLeftPolynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
      decodeRightPolynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine eq_zero_of_box_coeffs_zero (bidegree_derivative_combination hG (bidegree_decode_left (A' := N - 1) (T' := a * N) v)
      (bidegree_decode_right (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← derivative_relation_matrix_mul_vec, h, Pi.zero_apply]
  · intro h
    funext o
    rw [derivative_relation_matrix_mul_vec, h, specialized_coeff_zero, Pi.zero_apply]

lemma rank_add_finrank_ker_mul_vec {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma two_le_finrank_of_independent_pair {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have hSpanLe : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono hSpanLe
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma one_le_finrank_of_nonzero_mem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem polynomial_matrix_rank_criteria : specializedMatrixRankCriteria := by
  intro a N R _ G K _ φ hN hG
  rw [map_differential_matrix, map_derivative_relation_matrix]
  have : FiniteDimensional K (Fin (differentialColumnCount a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (syzygyColumnCount a N) → K) := inferInstance
  have hDiffKer : ∀ v, v ∈ LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin ↔
      DifferentialRelation (G.map (mapRingHom φ)) (decodeLeftPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (decodeRightPolynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, differential_matrix_kernel_iff hG]
  have hSyzKer : ∀ v, v ∈ LinearMap.ker (syzygyMatrix a N (G.map (mapRingHom φ))).mulVecLin ↔
      decodeLeftPolynomial (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        decodeRightPolynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, derivative_relation_kernel_iff hG]
  have hDiffRankNull : (differentialMatrix a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin) = differentialColumnCount a N :=
    rank_add_finrank_ker_mul_vec _
  have hSyzRankNull : (syzygyMatrix a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (syzygyMatrix a N (G.map (mapRingHom φ))).mulVecLin) = syzygyColumnCount a N :=
    rank_add_finrank_ker_mul_vec _
  have hg : bidegreeAtMost (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.derivative2
  have hg0 : (pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (differentialColumnCount a N) → K) ∈ LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (hDiffKer _).mpr ?_
    rw [decode_left_pair_coeff_vector _ hg, decode_right_pair_coeff_vector _ bidegree_zero, differential_relation_iff, differential_operator_derivative, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR hNonzero => ?_, fun H => ?_, fun x y hx hy hxy hNonzero => ?_⟩
  · have hle : LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (differentialColumnCount a N) → K)} := by
      intro v hWitness
      rw [hDiffKer] at hWitness
      obtain ⟨hw0, c, hc⟩ := H _ _ (bidegree_decode_left (A' := 2 * N) (T' := 2 * a * N) v)
        (bidegree_decode_right (A := N - 1) (T := a * N) v) hWitness
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (differentialColumnCount a N) → K)).mpr ⟨c, ?_⟩
      have e := pair_coeff_vector_decode (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_pair_coeff_vector] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (differentialColumnCount a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have hDistConeLe : Module.finrank K (LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (differentialColumnCount a N) → K) ∈
        LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (hDiffKer _).mpr ?_
      rw [decode_left_pair_coeff_vector _ hu, decode_right_pair_coeff_vector _ hw]
      exact hR
    have hli : LinearIndependent K ![(pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (differentialColumnCount a N) → K),
        pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (pair_coeff_vector_injective_on_box hg bidegree_zero bidegree_zero bidegree_zero (h0.trans pair_coeff_vector_zero.symm)).1
      · change c • pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          pairCoeffVector (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [smul_pair_coeff_vector, mul_zero] at hc
        have huw := pair_coeff_vector_injective_on_box (hg.const_mul3 c) bidegree_zero hu hw hc
        rcases hNonzero with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := two_le_finrank_of_independent_pair (V := Fin (differentialColumnCount a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (differentialMatrix a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (syzygyMatrix a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hWitness
      rw [hSyzKer] at hWitness
      obtain ⟨hx0, hy0⟩ := H _ _ (bidegree_decode_left (A' := N - 1) (T' := a * N) v)
        (bidegree_decode_right (A := N - 1) (T := a * N) v) hWitness
      have hv' := pair_coeff_vector_decode (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, pair_coeff_vector_zero] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at hSyzRankNull
    omega
  · have hWitness : (pairCoeffVector (N - 1) (a * N) (N - 1) (a * N) x y : Fin (syzygyColumnCount a N) → K) ∈
        LinearMap.ker (syzygyMatrix a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (hSyzKer _).mpr ?_
      rw [decode_left_pair_coeff_vector _ hx, decode_right_pair_coeff_vector _ hy]
      exact hxy
    have hVecNeZero : (pairCoeffVector (N - 1) (a * N) (N - 1) (a * N) x y : Fin (syzygyColumnCount a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := pair_coeff_vector_injective_on_box hx hy bidegree_zero bidegree_zero (h0.trans pair_coeff_vector_zero.symm)
      rcases hNonzero with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := one_le_finrank_of_nonzero_mem (V := Fin (syzygyColumnCount a N) → K) _ hWitness hVecNeZero
    have hDistConeLe : 1 ≤ Module.finrank K (LinearMap.ker (syzygyMatrix a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end ArithmeticCore.D
