/- Reading edition
Excludes injectivity in degree at most one and uses a rational shear with nonzero leading
coefficient to reduce bijectivity to a monic polynomial.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.RationalValues2

namespace Estimates5

open Polynomial

theorem finsupp_sum_exponents_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem exponent_sum_le_total_degree {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← finsupp_sum_exponents_fin_two]
  exact MvPolynomial.le_totalDegree hm

theorem eval_eq_sum_monomials (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem eval_of_total_degree_le_one {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := eval_eq_sum_monomials f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (exponent_sum_le_total_degree hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eval_eq_sum_monomials]

theorem not_injective_of_degree_le_one {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [eval_of_total_degree_le_one hf b (-a), eval_of_total_degree_le_one hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def shearLinearForm (c : ℚ) : BivariateRatPolynomial := C X + C (C c) * X

theorem shear_linear_natDegree_le_one (c : ℚ) : (shearLinearForm c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem shear_linear_coeff_one (c : ℚ) : (shearLinearForm c).coeff 1 = C c := by
  simp [shearLinearForm]

def shearedPolynomial (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : BivariateRatPolynomial :=
  MvPolynomial.eval₂ (C.comp C) ![shearLinearForm c, X] f

theorem evalEval_shearedPolynomial (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (shearedPolynomial f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, shearedPolynomial, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [shearLinearForm]

theorem shearedPolynomial_eq_sum (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    shearedPolynomial f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (shearLinearForm c ^ m 0 * X ^ m 1) := by
  simp [shearedPolynomial, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem sheared_monomial_natDegree_le (c a : ℚ) (i j : ℕ) :
    (C (C a) * (shearLinearForm c ^ i * X ^ j) : BivariateRatPolynomial).natDegree ≤ i + j := by
  calc (C (C a) * (shearLinearForm c ^ i * X ^ j) : BivariateRatPolynomial).natDegree ≤ (shearLinearForm c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (shearLinearForm c ^ i).natDegree + (X ^ j : BivariateRatPolynomial).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (shear_linear_natDegree_le_one c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem coeff_sheared_monomial_add (c a : ℚ) (i j : ℕ) :
    (C (C a) * (shearLinearForm c ^ i * X ^ j) : BivariateRatPolynomial).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (shear_linear_natDegree_le_one c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, shear_linear_coeff_one, map_mul, map_pow]

def topDegreeSlopePolynomial (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem sheared_natDegree_le_totalDegree (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (shearedPolynomial f c).natDegree ≤ f.totalDegree := by
  rw [shearedPolynomial_eq_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (sheared_monomial_natDegree_le c _ _ _).trans (exponent_sum_le_total_degree hm)

theorem sheared_coeff_totalDegree (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (shearedPolynomial f c).coeff f.totalDegree = C ((topDegreeSlopePolynomial f).eval c) := by
  rw [shearedPolynomial_eq_sum, finsetSum_coeff, topDegreeSlopePolynomial, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, coeff_sheared_monomial_add]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((sheared_monomial_natDegree_le c _ _ _).trans_lt
      (lt_of_le_of_ne (exponent_sum_le_total_degree hm) h))]
    simp

theorem top_degree_slope_ne_zero {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : topDegreeSlopePolynomial f ≠ 0 := by
  have hSupportNonempty : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hSupportNonempty fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← finsupp_sum_exponents_fin_two, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [topDegreeSlopePolynomial, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with hAtZero
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem rational_shear_bijective (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end Estimates5

open Polynomial Estimates5 in
theorem monic_bijection_reduction : Estimates5 := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact not_injective_of_degree_le_one (by omega) hf.1
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hd
  have hNotAllZero : ¬ ∀ r, (topDegreeSlopePolynomial f).eval r = 0 := fun h =>
    top_degree_slope_ne_zero hfNe (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 hNotAllZero
  set e := (topDegreeSlopePolynomial f).eval c
  have hcoeff : (C (C e⁻¹) * shearedPolynomial f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, sheared_coeff_totalDegree, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hDegEq : (C (C e⁻¹) * shearedPolynomial f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (sheared_natDegree_le_totalDegree f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * shearedPolynomial f c, ?_, hDegEq ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, hDegEq, hcoeff]
  · have h : ev (C (C e⁻¹) * shearedPolynomial f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, evalEval_shearedPolynomial]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (rational_shear_bijective c))

end ArithmeticCore.Deduction2.RationalValues2
