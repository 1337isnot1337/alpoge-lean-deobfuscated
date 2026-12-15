/- Reading edition
Establishes total degree bounds for bivariate polynomial operations, proves homogenization
identities, and shows that homogenized evaluations of degree-one elements lie in the
corresponding homogeneous image.
-/

module
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem total_degree_le_iff_coeff_degree : TotalDegreeLE d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem TotalDegreeLE.mono (h : TotalDegreeLE d q) (hd : d ≤ d') : TotalDegreeLE d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem TotalDegreeLE.natDegree_le2 (h : TotalDegreeLE d q) : q.natDegree ≤ d := by
  rcases total_degree_le_iff_coeff_degree.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem TotalDegreeLE.nat_degree_coeff_le_sub (h : TotalDegreeLE d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases total_degree_le_iff_coeff_degree.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem TotalDegreeLE.coeff_eq_zero_of_degree_exceeded (h : TotalDegreeLE d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem TotalDegreeLE.add (h : TotalDegreeLE d q) (h' : TotalDegreeLE d q') : TotalDegreeLE d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeff_eq_zero_of_degree_exceeded hlt, h'.coeff_eq_zero_of_degree_exceeded hlt, add_zero] at hij
  exact hij rfl

theorem TotalDegreeLE.sub2 (h : TotalDegreeLE d q) (h' : TotalDegreeLE d q') : TotalDegreeLE d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeff_eq_zero_of_degree_exceeded hlt, h'.coeff_eq_zero_of_degree_exceeded hlt, sub_zero] at hij
  exact hij rfl

theorem TotalDegreeLE.mul (h : TotalDegreeLE d q) (h' : TotalDegreeLE d' q') : TotalDegreeLE (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem TotalDegreeLE.pow (h : TotalDegreeLE d q) (m : ℕ) : TotalDegreeLE (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem TotalDegreeLE.sum2 {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, TotalDegreeLE d (f i)) :
    TotalDegreeLE d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (TotalDegreeLE d) (fun _ _ => TotalDegreeLE.add) (fun i j hij => by simp at hij) h

theorem total_degree_le_C {p : R[X]} (hp : p.natDegree ≤ d) : TotalDegreeLE d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem total_degree_le_Y : TotalDegreeLE 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem TotalDegreeLE.derivative2 (h : TotalDegreeLE d q) : TotalDegreeLE (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem TotalDegreeLE.map (h : TotalDegreeLE d q) (f : R →+* S) : TotalDegreeLE d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem TotalDegreeLE.of_map_injective4 {f : R →+* S} (hf : Function.Injective f)
    (h : TotalDegreeLE d (q.map (mapRingHom f))) : TotalDegreeLE d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem TotalDegreeLE.aeval_aeval_eq_triangular_sum [Algebra R S] (h : TotalDegreeLE d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.natDegree_le2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.nat_degree_coeff_le_sub j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem TotalDegreeLE.aeval_aeval_eq_homogeneous_eval_one [Algebra R S] (h : TotalDegreeLE d q) (u v : S) :
    aevalAeval u v q = homogeneousEval4 d q 1 u v := by
  rw [h.aeval_aeval_eq_triangular_sum, homogeneousEval4]
  simp only [one_pow, mul_one]

theorem homogenized_eval_scale [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    homogeneousEval4 d q (t * w) (t * u) (t * v) = t ^ d * homogeneousEval4 d q w u v := by
  simp only [homogeneousEval4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem TotalDegreeLE.homogeneous_eval_eq_pow_mul_aeval_aeval {E : Type} [Field E] [Algebra R E] (h : TotalDegreeLE d q) {w : E}
    (hw : w ≠ 0) (u v : E) : homogeneousEval4 d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.aeval_aeval_eq_homogeneous_eval_one, ← homogenized_eval_scale, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section Approximation3

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mem_homogeneous_image_iff {s : S} :
    s ∈ homogeneousEvalSpace R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [homogeneousEvalSpace, Submodule.mem_map]

theorem homogeneous_image_one_eq_span : homogeneousEvalSpace R e 1 = Submodule.span R (Set.range e) := by
  rw [homogeneousEvalSpace, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem mul_mem_homogeneous_image {s t : S} (hs : s ∈ homogeneousEvalSpace R e m) (ht : t ∈ homogeneousEvalSpace R e m') :
    s * t ∈ homogeneousEvalSpace R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_homogeneous_image_iff.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_homogeneous_image_iff.1 ht
  exact mem_homogeneous_image_iff.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem pow_mem_homogeneous_image {s : S} (hs : s ∈ homogeneousEvalSpace R e m) (j : ℕ) :
    s ^ j ∈ homogeneousEvalSpace R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_homogeneous_image_iff.1 hs
  exact mem_homogeneous_image_iff.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem homogenized_eval_mem_image {w u v : S} (hw : w ∈ homogeneousEvalSpace R e 1) (hu : u ∈ homogeneousEvalSpace R e 1)
    (hWitness : v ∈ homogeneousEvalSpace R e 1) (d : ℕ) (q : R[X][Y]) : homogeneousEval4 d q w u v ∈ homogeneousEvalSpace R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert mul_mem_homogeneous_image (pow_mem_homogeneous_image hu i)
    (mul_mem_homogeneous_image (pow_mem_homogeneous_image hWitness j) (pow_mem_homogeneous_image hw (d - i - j))) using 2
  omega

end Approximation3

end ArithmeticCore.FrobeniusProjectiveFiltration
