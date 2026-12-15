/- Reading edition
Proves that the minimal polynomial of a bounded element integral over independent bounded
coordinates has coefficients and degree bounded by an iterated growth function.
-/

module
public import P.AbelianHeights.C.ConeConstructionIngredients
public import P.Arithmetic.B.BoundedModelFromDifferentialData

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

private lemma bounded_X_unit : Bounded2 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem minimal_poly_bounded : MinimalPolyBounded := by
  intro G hG hT E g r t x hFamily ht hx hxi M hMMinpoly hM
  classical
  obtain ⟨⟨⟨hMAux, hResult, hSize, -, hQuot, hSpan, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, hPIn⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have hIterMono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => Good.iterate_growth_le_tower hG h le_rfl
  have hLeIter : ∀ k, g ≤ G^[k] g := fun k => Good.le_growth_iterate hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := Good.add_two_le_growth hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using hFamily.2.1
  have hFamilyIter : ∀ k, E.StructuralData (G^[k] g) t := fun k => IndependentParameterField.StructuralData.mono' hFamily (hLeIter k)
  have hx' : ∀ k, AlgOfSize2 (G^[k] g) E.y x := fun k => alg_of_size_mono2 (hLeIter k) hx
  obtain ⟨N, P, hNBound, -, hP⟩ := exists_monic_integral_relations hG hInt hQuot E (G^[1] g) r t (hFamilyIter 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (minimal_natDegree_le_of_scaled_root t M x hM (P ()) (hP ()).1 N hNBound.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have hPowBound : ∀ j, j ≤ G^[10] g → AlgOfSize2 (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : Bounded2 (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      bounded_of_le6 (by rw [mul_one]; exact hj.trans (hIterMono (by norm_num)))
        (bounded_pow4 bounded_X_unit j)
    rw [← it]
    refine (hResult E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using bounded_C2 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have hIntegralBound : ∀ z : E.K, AlgOfSize2 (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      AlgOfSize2 (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine hSize E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(hFamilyIter 12).1, ?_, ?_⟩
      (not_algebraic_independent_of_integral hzi)
    · simpa using Good.val_add_le hG (hr.trans (hLeIter 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (hFamilyIter 12).2.2 k
  let E' : IndependentParameterField := { K := E.K, τ := Fin r, y := t, indep := ht }
  have hCardLe : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (hLeIter 13)
  have hFamilyY : E'.StructuralData (G^[13] g) E'.y :=
    ⟨hCardLe, hCardLe, fun k => alg_of_size_mono2 (pos 12) (alg_of_size_one_parameter t k)⟩
  have hFamilyPow : E'.StructuralData (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨hFamilyY.1, by simpa using hm.trans (hIterMono (i := 10) (j := 13) (by norm_num)), fun j =>
      hIntegralBound _ (hPowBound j (by have := j.2; omega)) (hxi.pow _)⟩
  have hEvalZero : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => mem_span_powers_of_mem_adjoin_scaled t M hMMinpoly x hEvalZero 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, hRepr⟩ := exists_coordinate_realization hG hSpan hQuot E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) hFamilyPow hFamilyY (hIntegralBound _ (hPowBound M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := coeffs_eq_zero_of_power_combination_zero t M hMMinpoly x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (hRepr j).2.2.2.1)
      (fun j => by
        have h := (hRepr j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, pow_natDegree_eq_neg_lower_sum t M hMMinpoly x hEvalZero]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have hCoeffBound : ∀ j : Fin M.natDegree, Bounded2 (G^[16] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize2 (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (hMAux E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (hRepr j).1)
        (by rw [← it]; exact (hRepr j).1)).2.2.1
    rw [← it]
    refine hPIn E' (G^[15] g) (M.coeff j) (hCardLe.trans (hIterMono (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (hIterMono (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact bounded_of_le6 (hIterMono (by norm_num)) (hCoeffBound ⟨k, hk⟩)
  · rw [hk, hMMinpoly.coeff_natDegree]
    exact bounded_C2 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift
