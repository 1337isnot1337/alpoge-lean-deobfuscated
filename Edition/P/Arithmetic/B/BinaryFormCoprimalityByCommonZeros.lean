/- Reading edition
Proves that homogeneous binary forms with no common nonzero geometric root are relatively
prime by finding a nonzero root of the leading homogeneous component of a nonunit common
divisor.
-/

module
public import P.Arithmetic.I.IterateMonomialIndependenceStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

namespace RelPrimeOfNoCommonNonzeroRoot

theorem top_component_mul2 {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have key : ∀ i ∈ Finset.range (p.totalDegree + 1), ∀ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent (p.totalDegree + q.totalDegree)
          (homogeneousComponent i p * homogeneousComponent j q) =
        if i = p.totalDegree ∧ j = q.totalDegree then
          homogeneousComponent i p * homogeneousComponent j q else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)))]
    simp only [Finset.mem_range] at hi hj
    exact if_congr (by omega) rfl rfl
  have e : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent i p * homogeneousComponent j q := by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]
  rw [e, map_sum,
    Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and]

theorem nonunit_divisor_top_component_dvd {F : Type*} [Field F] {W d : MvPolynomial (Fin 2) F} {D : ℕ}
    (hW : W.IsHomogeneous D) (hNeZero95 : W ≠ 0) (hd : d ∣ W) (hu : ¬ IsUnit d) :
    0 < d.totalDegree ∧ homogeneousComponent d.totalDegree d ∣ W := by
  obtain ⟨q, rfl⟩ := hd
  have hdNeZero : d ≠ 0 := left_ne_zero_of_mul hNeZero95
  have hqNeZero : q ≠ 0 := right_ne_zero_of_mul hNeZero95
  refine ⟨Nat.pos_of_ne_zero fun h => hu ?_, ?_⟩
  · rw [totalDegree_eq_zero_iff_eq_C.1 h] at hdNeZero ⊢
    exact (Ne.isUnit fun h0 => hdNeZero (by rw [h0, map_zero])).map C
  · have hDegSum : D = d.totalDegree + q.totalDegree := by
      rw [← hW.totalDegree hNeZero95, totalDegree_mul_of_isDomain hdNeZero hqNeZero]
    refine ⟨homogeneousComponent q.totalDegree q, ?_⟩
    rw [← top_component_mul2, ← hDegSum, homogeneousComponent_eq_self hW]

theorem exists_nonzero_root_of_homogeneous {K : Type*} [Field K] [IsAlgClosed K] {h : MvPolynomial (Fin 2) K}
    {n : ℕ} (hh : h.IsHomogeneous n) (hn : 0 < n) : ∃ x : Fin 2 → K, x ≠ 0 ∧ eval x h = 0 := by
  set g : Polynomial K := aeval ![Polynomial.X, 1] h with hg
  have hgh : g.homogenize n = h := Polynomial.homogenize_eq_of_isHomogeneous hh hg.symm
  by_cases h0 : g.natDegree = 0
  · refine ⟨![1, 0], fun e => by simpa using congr_fun e 0, ?_⟩
    rw [← hgh, Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.homogenize_C]
    simp [hn.ne']
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun e => h0 (Polynomial.natDegree_eq_of_degree_eq_some e)
    refine ⟨![z, 1], fun e => by simpa using congr_fun e 1, ?_⟩
    have hEvalDehom : ∀ p : MvPolynomial (Fin 2) K,
        Polynomial.eval z (aeval ![Polynomial.X, 1] p) = eval ![z, 1] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [hp]
    rw [← hEvalDehom, ← hg]
    exact hz

end RelPrimeOfNoCommonNonzeroRoot

open RelPrimeOfNoCommonNonzeroRoot in
theorem rel_prime_of_no_common_nonzero_root : RelPrimeOfNoCommonNonzeroRoot := by
  intro F _ U V D D' hU hV hHouseZero d hdU hdDvdV
  by_contra hu
  have hUorV : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    have := hHouseZero ![1, 0] (by simp [hc.1]) (by simp [hc.2])
    simpa using congr_fun this 0
  have hpos : 0 < d.totalDegree ∧ ∀ {W : MvPolynomial (Fin 2) F} {E : ℕ}, W.IsHomogeneous E → d ∣ W →
      homogeneousComponent d.totalDegree d ∣ W := by
    refine ⟨?_, fun {W E} hW hDvd52 => ?_⟩
    · rcases hUorV with h | h
      · exact (nonunit_divisor_top_component_dvd hU h hdU hu).1
      · exact (nonunit_divisor_top_component_dvd hV h hdDvdV hu).1
    · by_cases hNeZero95 : W = 0
      · rw [hNeZero95]; exact dvd_zero _
      · exact (nonunit_divisor_top_component_dvd hW hNeZero95 hDvd52 hu).2
  set t := homogeneousComponent d.totalDegree d
  obtain ⟨x, hx0, hx⟩ := exists_nonzero_root_of_homogeneous
    ((homogeneousComponent_isHomogeneous d.totalDegree d).map (algebraMap F (AlgebraicClosure F))) hpos.1
  have hxt : aeval x t = 0 := by rwa [eval_map, ← aeval_def] at hx
  have hDvdEval : ∀ {W : MvPolynomial (Fin 2) F}, t ∣ W → aeval x W = 0 := by
    rintro W ⟨q, rfl⟩
    rw [map_mul, hxt, zero_mul]
  exact hx0 (hHouseZero x (hDvdEval (hpos.2 hU hdU)) (hDvdEval (hpos.2 hV hdDvdV)))

end ArithmeticCore.UniformDegreeBound2
