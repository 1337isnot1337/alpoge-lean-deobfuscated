/- Reading edition
Constructs, for a point with nonzero coordinate b, a maximal ideal of the affine chart and
an evaluation map on its local ring, deriving place properties from homogeneous polynomial
identities.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace local_ring_evaluation_reduction

open MvPolynomial ArithmeticCore.V.SchemeSetting2

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem aeval_smul_monomial (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem aeval_smul_of_is_homogeneous9 {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_smul_monomial, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem degree_le_total_degree_of_mem_support3 {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem is_homogeneous_hom2 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := degree_le_total_degree_of_mem_support3 hd
    omega)

theorem aeval_hom_eq_pow_mul_aeval (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_smul_monomial]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := degree_le_total_degree_of_mem_support3 hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section PrimeSplitting

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def RespectsChartRelations : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem mem_chart_iff2 {a : K} :
    a ∈ X.chart2 b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [ImportedModel.chart2, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def chartPointValue (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem chart_point_value_eq_aeval (hConsistent3 : RespectsChartRelations X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : chartPointValue X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [chartPointValue, dite_eq_left_of_eq_true (eq_true h)]
  exact hConsistent3 _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def chartEval5 (hConsistent3 : RespectsChartRelations X b u) : X.chart2 b →ₐ[L] L where
  toFun s := chartPointValue X b u s
  map_one' := by simpa using chart_point_value_eq_aeval hConsistent3 (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (mem_chart_iff2 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mem_chart_iff2 X b).1 t.2
    rw [Subalgebra.coe_mul, chart_point_value_eq_aeval hConsistent3 (P := P * Q) (by rw [map_mul, hP, hQ]), chart_point_value_eq_aeval hConsistent3 hP,
      chart_point_value_eq_aeval hConsistent3 hQ, map_mul]
  map_zero' := by simpa using chart_point_value_eq_aeval hConsistent3 (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (mem_chart_iff2 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mem_chart_iff2 X b).1 t.2
    rw [Subalgebra.coe_add, chart_point_value_eq_aeval hConsistent3 (P := P + Q) (by rw [map_add, hP, hQ]), chart_point_value_eq_aeval hConsistent3 hP,
      chart_point_value_eq_aeval hConsistent3 hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, chart_point_value_eq_aeval hConsistent3 (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def chartEvalPrime2 (hConsistent3 : RespectsChartRelations X b u) : PrimeSpectrum (X.chart2 b) :=
  ⟨RingHom.ker (chartEval5 X b u hConsistent3), RingHom.ker_isPrime _⟩

theorem kernel_prime_is_maximal (hConsistent3 : RespectsChartRelations X b u) : (chartEvalPrime2 X b u hConsistent3).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (chartEval5 X b u hConsistent3) fun c =>
    ⟨algebraMap L _ c, (chartEval5 X b u hConsistent3).commutes c⟩

theorem mem_local_ring_iff_exists_fraction (hConsistent3 : RespectsChartRelations X b u) {r : K} : r ∈ X.localRing2 b (chartEvalPrime2 X b u hConsistent3) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (mem_chart_iff2 X b).1 s.2
    obtain ⟨P, hP⟩ := (mem_chart_iff2 X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change chartPointValue X b u s = 0
    rw [chart_point_value_eq_aeval hConsistent3 hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (mem_chart_iff2 X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : chartPointValue X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [chart_point_value_eq_aeval hConsistent3 rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.chart2 b
      exact h ▸ (mem_chart_iff2 X b).2 ⟨P, rfl⟩

variable (X b u) in
def evalChartFraction (r : K) : L := by
  classical
  exact if h : ∃ polyPair3 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u polyPair3.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) polyPair3.2 * r = aeval (fun i => X.x i / X.x b) polyPair3.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem eval_bivariate_eq_div (hConsistent3 : RespectsChartRelations X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    evalChartFraction X b u r = aeval u P / aeval u S := by
  have h' : ∃ polyPair3 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u polyPair3.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) polyPair3.2 * r = aeval (fun i => X.x i / X.x b) polyPair3.1 :=
    ⟨(P, S), hS, h⟩
  rw [evalChartFraction, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := hConsistent3 (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (hConsistent3 : RespectsChartRelations X b u) : compare_of_coordinate_dependence (chartEvalPrime2 X b u hConsistent3) →ₐ[L] L where
  toFun r := evalChartFraction X b u r
  map_one' := by
    rw [OneMemClass.coe_one, eval_bivariate_eq_div hConsistent3 (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (mem_local_ring_iff_exists_fraction hConsistent3).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (mem_local_ring_iff_exists_fraction hConsistent3).1 t.2
    rw [MulMemClass.coe_mul, eval_bivariate_eq_div hConsistent3 hS h, eval_bivariate_eq_div hConsistent3 hT h',
      eval_bivariate_eq_div hConsistent3 (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, eval_bivariate_eq_div hConsistent3 (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (mem_local_ring_iff_exists_fraction hConsistent3).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (mem_local_ring_iff_exists_fraction hConsistent3).1 t.2
    rw [AddMemClass.coe_add, eval_bivariate_eq_div hConsistent3 hS h, eval_bivariate_eq_div hConsistent3 hT h',
      eval_bivariate_eq_div hConsistent3 (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change evalChartFraction X b u (algebraMap L K c) = c
    rw [eval_bivariate_eq_div hConsistent3 (P := C c) (S := 1) (by simp) (by simp)]
    simp

end PrimeSplitting

theorem point_evaluation_via_local_ring : LocalRingEvaluationReduction := by
  intro cp L K _ _ _ X y b hy hb
  have hConsistent3 : RespectsChartRelations X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have hDivEq : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨chartEvalPrime2 X b _ hConsistent3, ev X b _ hConsistent3, kernel_prime_is_maximal hConsistent3, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, hGH, hr, hEval⟩
    have hEvalHNeZero : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [hDivEq, aeval_smul_of_is_homogeneous9 hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hGH
    have hEvalXNeZero : aeval X.x H ≠ 0 := by
      intro h0
      apply hEvalHNeZero
      have := hConsistent3 H 0 (by rw [hx, aeval_smul_of_is_homogeneous9 hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, aeval_smul_of_is_homogeneous9 hH, aeval_smul_of_is_homogeneous9 hG, hr]
      field_simp
    refine ⟨(mem_local_ring_iff_exists_fraction hConsistent3).2 ⟨G, H, hEvalHNeZero, hrel⟩, ?_⟩
    change evalChartFraction X b _ r = v
    rw [eval_bivariate_eq_div hConsistent3 hEvalHNeZero hrel, hEval, hDivEq, aeval_smul_of_is_homogeneous9 hH,
      aeval_smul_of_is_homogeneous9 hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, hSpec⟩
    obtain ⟨P, S, hS, hrel⟩ := (mem_local_ring_iff_exists_fraction hConsistent3).1 h
    have hValEq : evalChartFraction X b _ r = v := hSpec
    rw [eval_bivariate_eq_div hConsistent3 hS hrel] at hValEq
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have hDegLe : S.totalDegree ≤ e := le_max_right _ _
    have hEvalSNeZero : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := hConsistent3 S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, is_homogeneous_hom2 b hPe, is_homogeneous_hom2 b hDegLe, ?_, ?_, ?_⟩
    · rw [aeval_hom_eq_pow_mul_aeval b hDegLe y hb, ← hDivEq]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [aeval_hom_eq_pow_mul_aeval b hPe X.x hxb, aeval_hom_eq_pow_mul_aeval b hDegLe X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [aeval_hom_eq_pow_mul_aeval b hPe y hb, aeval_hom_eq_pow_mul_aeval b hDegLe y hb, ← hDivEq, ← hValEq]
      field_simp

end local_ring_evaluation_reduction

theorem local_ring_evaluation_reduction : LocalRingEvaluationReduction :=
  local_ring_evaluation_reduction.point_evaluation_via_local_ring

end ArithmeticCore.imports
